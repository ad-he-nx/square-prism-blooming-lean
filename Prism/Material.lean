module

public import Prism.MaterialFrame
public import Prism.MaterialPlane

/-! Equivalence of the pointwise distance model and the affine model for
the specified cut. The proof uses injectivity only on the sheet interior. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

namespace Material
variable {h : ℝ}

theorem Pose.rigid {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) (ha : Anchored h f) :
    Prism.rigid h (recover hh f) := by
  let s := recover hh f
  have eq {a b : Label} (am : a ∈ sheet h) (bm : b ∈ sheet h) (ab : Glued h a b) :
      place s a = place s b :=
    ((hf.agrees hh ha) am).trans ((hf.glued ab).trans ((hf.agrees hh ha) bm).symm)
  intro i
  have e (y : ℝ) (hy : eIncl (mate i) y) :
      (s i).e.atXY 0 y = base 0 y ∧ (s i).e.atXY h y = (s i).u.atXY 0 y := by
    obtain ⟨h₀,h₁,hb,hu⟩ := attachedE hh hy
    exact ⟨flip_inj i (eq h₀ hb (.be i y hy)),flip_inj i (eq h₁ hu (.eu i y hy))⟩
  have w (x : ℝ) (hx : fIncl i x) :
      (s i).u.atXY x 0 = (s i).f.atXY x 0 ∧ (s i).f.atXY x h = (s i).l.atXY x 0 := by
    obtain ⟨h₀,h₁,hu,hl⟩ := attachedF hh hx
    exact ⟨flip_inj i (eq h₀ hu (.uf i x hx)).symm,flip_inj i (eq h₁ hl (.fl i x hx))⟩
  obtain ⟨a,b,hab,ea,eb⟩ := two_e (mate i)
  obtain ⟨c,d,hcd,fc,fd⟩ := two_f i
  exact Branch.rigid_two hab hcd (hf.isometry hh (.e i)) (hf.isometry hh (.u i))
    (hf.isometry hh (.f i)) (hf.isometry hh (.l i)) (e a ea).1 (e b eb).1 (e a ea).2 (e b eb).2
    (w c fc).1 (w d fd).1 (w c fc).2 (w d fd).2

theorem Pose.clear {f : Label → Pt} (hf : Pose h f) (hh : 0 < h) (ha : Anchored h f) :
    Unobstructed squareTiles h (recover hh f) := by
  intro a am b bm e
  apply hf.free am bm
  exact ((hf.agrees hh ha) (inside_sheet _ am)).symm.trans
    (e.trans ((hf.agrees hh ha) (inside_sheet _ bm)))

theorem of_scene {s : Scene} (hs : rigid h s) (hu : Unobstructed squareTiles h s) :
    Pose h (place s) := by
  have hr (p : Plate) : (p.plane s).rigid := by
    cases p with
    | b => norm_num [Plate.plane,rootPlane,Plane.rigid,Pt.X,Pt.Y,Pt.Z]
    | e i => exact (hs i).1
    | u i => exact (hs i).2.1
    | f i => exact (hs i).2.2.1
    | l i => exact (hs i).2.2.2.1
  refine ⟨?_,fun g => g.eval hs,hu⟩
  intro p x y X Y _ _
  unfold chart
  rw [place_eq,place_eq,flip_dist,Panel.dist_formula (hr p)]

theorem of_path {s : ℝ → Scene} (hm : ∀ i, Branch.Moves (fun t => s t i) interval)
    (hs : ∀ t ∈ interval, rigid h (s t) ∧ Unobstructed squareTiles h (s t)) :
    Motion h (fun t => place (s t)) := by
  refine ⟨?_,fun t ht => of_scene (hs t ht).1 (hs t ht).2⟩
  intro z _
  have cm {P : ℝ → Plane} (hc : Plane.Moves P interval) (i : Side) (x y : ℝ) :
      ContinuousOn (fun t => local3 i ((P t).atXY x y)) interval := by
    apply flip_cont
    obtain ⟨ho,hu,hv⟩ := hc
    unfold Plane.atXY Pt.X Pt.Y Pt.Z
    fun_prop
  cases z with
  | b _ _ => exact continuousOn_const
  | e i x y => exact cm (hm i).1 i x y
  | u i x y => exact cm (hm i).2.1 i x y
  | f i x y => exact cm (hm i).2.2.1 i x y
  | l i x y => exact cm (hm i).2.2.2 i x y

end Material

theorem MaterialBloom.blooms {h : ℝ} (hh : 0 < h) (m : MaterialBloom h) :
    Blooms squareTiles h := by
  obtain ⟨f,hf,ha,h₀,h₁⟩ := Material.normalized hh m
  refine ⟨fun t => Material.recover hh (f t),hf.moves hh,Material.recover_eq hh h₀,
    Material.recover_eq hh h₁,fun t ht => ?_⟩
  exact ⟨(hf.pose t ht).rigid hh (ha t ht),(hf.pose t ht).clear hh (ha t ht)⟩

theorem Blooms.material {h : ℝ} (hm : Blooms squareTiles h) : MaterialBloom h := by
  obtain ⟨s,hc,h₀,h₁,hs⟩ := hm
  refine ⟨fun t => place (s t),Material.of_path hc hs,?_,?_⟩
  · dsimp only
    rw [h₀]
    exact fun _ _ _ _ => rfl
  · dsimp only
    rw [h₁]
    exact fun _ _ _ _ => rfl

theorem material_iff_blooms {h : ℝ} (hh : 0 < h) : MaterialBloom h ↔ Blooms squareTiles h :=
  ⟨MaterialBloom.blooms hh,Blooms.material⟩

end Prism
