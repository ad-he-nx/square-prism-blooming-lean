module

public import Prism.MaterialChart
public import Prism.RootFrame

/-! Motions defined directly on the material of the cut surface.
The two endpoint shapes are specified up to Euclidean congruence, expressed
as equality of all pairwise squared distances. There is no prescribed
global frame, hinge parameterization, or extension across cut edges. -/
@[expose] public noncomputable section
namespace Prism.Material
open Set Panel

def chart (f : Label → Pt) (p : Plate) (x y : ℝ) : Pt := f (p.atXY x y)

structure Pose (h : ℝ) (f : Label → Pt) : Prop where
  distances : ∀ p : Plate, Preserves (p.domain h) (chart f p)
  glued : ∀ {a b}, Glued h a b → f a = f b
  free : InjOn f (inside squareTiles h)

structure Motion (h : ℝ) (f : ℝ → Label → Pt) : Prop where
  cont : ∀ z ∈ sheet h, ContinuousOn (fun t => f t z) interval
  pose : ∀ t ∈ interval, Pose h (f t)

def Congruent (h : ℝ) (f g : Label → Pt) : Prop :=
  ∀ a ∈ sheet h, ∀ b ∈ sheet h, dist2 (f a) (f b) = dist2 (g a) (g b)

def Anchored (h : ℝ) (f : Label → Pt) : Prop :=
  ∀ x y, Plate.b.domain h x y → f (.b x y) = base x y

theorem place_anchored (h : ℝ) (s : Scene) : Anchored h (place s) := fun _ _ _ => rfl

variable {h : ℝ}

theorem Pose.apply {f : Label → Pt} (hf : Pose h f) {g : Pt → Pt}
    (hi : Function.Injective g) (hd : ∀ x y, dist2 (g x) (g y) = dist2 x y) :
    Pose h (fun z => g (f z)) := by
  refine ⟨?_,fun e => congrArg g (hf.glued e), fun {_} ha {_} hb he => hf.free ha hb (hi he)⟩
  intro p x y X Y hx hX
  unfold chart
  rw [hd]
  exact hf.distances p x y X Y hx hX

theorem Congruent.apply {f g : Label → Pt} (hf : Congruent h f g) {v : Pt → Pt}
    (hd : ∀ x y, dist2 (v x) (v y) = dist2 x y) : Congruent h (fun z => v (f z)) g := by
  intro a ha b hb
  rw [hd,hf a ha b hb]

def root (hh : 0 < h) (f : Label → Pt) := Panel.lift (anchor hh .b) (chart f .b)

def fixed (hh : 0 < h) (f : Label → Pt) (z : Label) := Frame.view (root hh f) (f z)

theorem Pose.root_rigid {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) :
    (root hh f).rigid := Panel.rigid _ (hf.distances .b)

theorem Pose.anchored {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) :
    Anchored h (fixed hh f) := by
  intro x y hxy
  unfold fixed
  have he : (root hh f).atXY x y = f (.b x y) :=
    Panel.agrees _ (hf.distances .b) hxy
  rw [← he,Frame.root (hf.root_rigid hh)]

theorem Motion.fixed {f : ℝ → Label → Pt} (hf : Motion h f) (hh : 0 < h) :
    Motion h (fun t => Material.fixed hh (f t)) := by
  refine ⟨?_,fun t ht => ?_⟩
  · intro z hz
    have hc : Plane.Moves (fun t => root hh (f t)) interval :=
      Panel.moves _ (f:=fun t => chart (f t) .b) (fun x y hxy => hf.cont _ hxy)
    exact Frame.moves hc (hf.cont z hz)
  · have hr := (hf.pose t ht).root_rigid hh
    exact (hf.pose t ht).apply (Frame.inj hr) (Frame.dist hr)

theorem Congruent.fixed {f g : Label → Pt} (hc : Congruent h f g)
    (hf : Pose h f) (hh : 0 < h) : Congruent h (Material.fixed hh f) g :=
  hc.apply (Frame.dist (hf.root_rigid hh))

end Prism.Material

namespace Prism

/-- A pointwise-continuous motion of the cut material from the folded
shape to the prescribed flat shape, up to arbitrary Euclidean congruence. -/
def MaterialBloom (h : ℝ) : Prop :=
  ∃ f : ℝ → Label → Pt, Material.Motion h f ∧
    Material.Congruent h (f 0) (place (origin h)) ∧
    Material.Congruent h (f 1) (place (spread h))

end Prism
