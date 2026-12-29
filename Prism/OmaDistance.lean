module

public import Prism.Material
public import Prism.FlatChart

/-! Euclidean distances in the public formulation agree with the
Cartesian distances used in the material model. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture Material

theorem dist_coord (x y : Pt) : dist (p3 x) (p3 y) ^ 2 = Panel.dist2 x y := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  rfl

theorem dist_back (x y : Space) : Panel.dist2 (p3.symm x) (p3.symm y) = dist x y ^ 2 := by
  rw [← dist_coord,p3.apply_symm_apply,p3.apply_symm_apply]

theorem orig_dist {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold)
    (p : Plate) {x y X Y : ℝ} (hx : p.domain h x y) (hX : p.domain h X Y) :
    dist (fold (paperAt h p (x,y))) (fold (paperAt h p (X,Y))) ^ 2 =
      (x-X)^2+(y-Y)^2 := by
  change dist (fold (flatLabel h (p.atXY x y))) (fold (flatLabel h (p.atXY X Y))) ^ 2 = _
  rw [hf.eval _ hx,hf.eval _ hX,foldedLabel,foldedLabel,dist_coord]
  exact (of_scene (origin_rigid h) (starts hh)).distances p x y X Y hx hX

theorem plan_dist {h : ℝ} (hh : 0 < h)
    (p : Plate) {x y X Y : ℝ} (hx : p.domain h x y) (hX : p.domain h X Y) :
    dist (flat (paperAt h p (x,y))) (flat (paperAt h p (X,Y))) ^ 2 =
      (x-X)^2+(y-Y)^2 := by
  change dist (flat (flatLabel h (p.atXY x y))) (flat (flatLabel h (p.atXY X Y))) ^ 2 = _
  rw [flat_eval,flat_eval,dist_coord]
  exact (of_scene (spread_rigid h) (ends hh)).distances p x y X Y hx hX

theorem dist_on_patch {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold)
    {p : Plate} {x y : Paper} (hx : x ∈ patch h p) (hy : y ∈ patch h p) :
    dist (flat x) (flat y) = dist (fold x) (fold y) := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := hx
  obtain ⟨⟨c,d⟩,hc,rfl⟩ := hy
  have ha' : p.domain h a b := show (a,b) ∈ region h p from interior_subset ha
  have hc' : p.domain h c d := show (c,d) ∈ region h p from interior_subset hc
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [plan_dist hh p ha' hc',orig_dist hh hf p ha' hc']

end Prism.Oma
