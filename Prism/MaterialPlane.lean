module

public import Prism.MaterialData

/-! Reconstruct one affine isometric embedding for each plate.
For a moving plate the three material anchors are fixed in the material
coordinates. Thus every reconstructed coefficient varies continuously. -/
@[expose] public noncomputable section
namespace Prism.Material
open Set Panel

def Plate.side : Plate → Side
  | .b => (false,true)
  | .u i | .e i | .f i | .l i => i

def Plate.plane (s : Scene) : Plate → Plane
  | .b => rootPlane
  | .u i => (s i).u
  | .e i => (s i).e
  | .f i => (s i).f
  | .l i => (s i).l

theorem flip (i : Side) (x : Pt) : local3 i (local3 i x) = x := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [local3,G,Pt.X,Pt.Y,Pt.Z]

theorem flip_inj (i : Side) : Function.Injective (local3 i) :=
  (show Function.LeftInverse (local3 i) (local3 i) from flip i).injective

theorem flip_dist (i : Side) (x y : Pt) : dist2 (local3 i x) (local3 i y) = dist2 x y := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [local3,G,dist2,Pt.X,Pt.Y,Pt.Z] <;> ring

theorem flip_cont {I : Set ℝ} {x : ℝ → Pt} (i : Side) (hx : ContinuousOn x I) :
    ContinuousOn (fun t => local3 i (x t)) I := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [local3,G,Pt.X,Pt.Y,Pt.Z,ite_true,Bool.false_eq_true,
    ite_false] <;> fun_prop

theorem place_eq (s : Scene) (p : Plate) (x y : ℝ) :
    place s (p.atXY x y) = local3 p.side ((p.plane s).atXY x y) := by
  cases p with
  | b => rw [Plate.plane,rootPlane_at]; rfl
  | e _ | u _ | f _ | l _ => rfl

variable {h : ℝ}

def inChart (f : Label → Pt) (p : Plate) (x y : ℝ) :=
  local3 p.side (f (p.atXY x y))

def embedding (hh : 0 < h) (f : Label → Pt) (p : Plate) :=
  Panel.lift (anchor hh p) (inChart f p)

def recover (hh : 0 < h) (f : Label → Pt) : Scene := fun i =>
  ⟨embedding hh f (.e i),embedding hh f (.u i),
   embedding hh f (.f i),embedding hh f (.l i)⟩

theorem Pose.preserves {f : Label → Pt} (hf : Pose h f) (p : Plate) :
    Preserves (p.domain h) (inChart f p) := by
  intro x y X Y hx hX
  unfold inChart
  rw [flip_dist]
  exact hf.distances p _ _ _ _ hx hX

theorem Pose.isometry {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) (p : Plate) :
    (embedding hh f p).rigid := Panel.rigid _ (hf.preserves p)

theorem Pose.eval {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) (p : Plate)
    {x y : ℝ} (hxy : p.domain h x y) :
    local3 p.side ((embedding hh f p).atXY x y) = f (p.atXY x y) := by
  unfold embedding
  rw [Panel.agrees _ (hf.preserves p) hxy]
  exact flip _ _

theorem Pose.agrees {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) (ha : Anchored h f) :
    EqOn (place (recover hh f)) f (sheet h) := by
  intro z hz
  cases z with
  | b x y => exact (ha x y hz).symm
  | e i x y => exact hf.eval hh (.e i) (x:=x) (y:=y) hz
  | u i x y => exact hf.eval hh (.u i) (x:=x) (y:=y) hz
  | f i x y => exact hf.eval hh (.f i) (x:=x) (y:=y) hz
  | l i x y => exact hf.eval hh (.l i) (x:=x) (y:=y) hz

theorem recover_eq (hh : 0 < h) {f : Label → Pt} {s : Scene}
    (he : EqOn f (place s) (sheet h)) : recover hh f = s := by
  have eq (p : Plate) : embedding hh f p = p.plane s := by
    symm
    apply Panel.unique (anchor hh p)
    intro x y hxy
    unfold inChart
    rw [he (show p.atXY x y ∈ sheet h from hxy),place_eq,flip]
  funext i
  unfold recover
  rw [eq,eq,eq,eq]
  rfl

theorem Motion.moves {f : ℝ → Label → Pt} (hf : Motion h f) (hh : 0 < h) (i : Side) :
    Branch.Moves (fun t => recover hh (f t) i) interval := by
  have each (p : Plate) : Plane.Moves (fun t => embedding hh (f t) p) interval :=
    Panel.moves _ (f:=fun t => inChart (f t) p)
      (fun x y hxy => flip_cont p.side (hf.cont (p.atXY x y) hxy))
  exact ⟨each (.e i),each (.u i),each (.f i),each (.l i)⟩

end Prism.Material
