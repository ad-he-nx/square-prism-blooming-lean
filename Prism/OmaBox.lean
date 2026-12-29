module

public import Prism.Coordinates

/-! Affine dimensions and relative interiors of coordinate boxes, allowing
some factors to degenerate to points. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture

def block (A B C : Set ℝ) : Set Space := p3 '' (A ×ˢ B ×ˢ C)

theorem block_mem {A B C : Set ℝ} {w : Space} :
    w ∈ block A B C ↔ w 0 ∈ A ∧ w 1 ∈ B ∧ w 2 ∈ C := by
  constructor
  · rintro ⟨⟨x,y,z⟩,h,rfl⟩
    exact h
  · intro hm
    exact ⟨p3.symm w,hm,p3.apply_symm_apply _⟩

theorem body_mem {h : ℝ} {w : Space} :
    w ∈ body h ↔ w 0 ∈ Icc (0:ℝ) 1 ∧ w 1 ∈ Icc (0:ℝ) 1 ∧ w 2 ∈ Icc (0:ℝ) h :=
  block_mem

private theorem dim_map (X : Set Pt) :
    Module.finrank ℝ (vectorSpan ℝ (p3 '' X)) = Module.finrank ℝ (vectorSpan ℝ X) := by
  let e := p3.toLinearEquiv.toAffineEquiv.toAffineMap
  change Module.finrank ℝ (vectorSpan ℝ (e '' X)) = _
  rw [← AffineMap.map_vectorSpan]
  exact p3.toLinearEquiv.finrank_map_eq _

theorem dim_block {A B C : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (block A B C)) =
    Module.finrank ℝ (vectorSpan ℝ A) +
    (Module.finrank ℝ (vectorSpan ℝ B) + Module.finrank ℝ (vectorSpan ℝ C)) := by
  rw [block,dim_map,vectorSpan_prod_eq ha (hb.prod hc),vectorSpan_prod_eq hb hc,
      (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,
      (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]

theorem dim_point (a : ℝ) : Module.finrank ℝ (vectorSpan ℝ ({a} : Set ℝ)) = 0 := by
  exact Submodule.finrank_eq_zero.mpr (vectorSpan_singleton _ _)

theorem dim_range {a : ℝ} (ha : 0 < a) :
    Module.finrank ℝ (vectorSpan ℝ (Icc 0 a)) = 1 := by
  have hn : Module.finrank ℝ (vectorSpan ℝ (Icc 0 a)) ≠ 0 := by
    intro he
    exact ha.ne (((vectorSpan_eq_bot_iff_subsingleton _).mp
      (Submodule.finrank_eq_zero.mp he)) (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le))
  have hl := (vectorSpan ℝ (Icc 0 a)).finrank_le
  rw [Module.finrank_self] at hl
  omega

theorem inside_block {A B C : Set ℝ} {x y z : ℝ}
    (hx : x ∈ intrinsicInterior ℝ A) (hy : y ∈ intrinsicInterior ℝ B)
    (hz : z ∈ intrinsicInterior ℝ C) :
    p3 (x,y,z) ∈ intrinsicInterior ℝ (block A B C) := by
  change p3 (x,y,z) ∈ intrinsicInterior ℝ (p3.toContinuousAffineEquiv '' (A ×ˢ B ×ˢ C))
  rw [ContinuousAffineEquiv.intrinsicInterior_image,
      intrinsicInterior_prod_eq,intrinsicInterior_prod_eq]
  exact ⟨(x,y,z),⟨hx,hy,hz⟩,rfl⟩

theorem inside_point (a : ℝ) : a ∈ intrinsicInterior ℝ ({a} : Set ℝ) := by
  rw [intrinsicInterior_singleton]; exact rfl

theorem inside_range {a x : ℝ} (hx : x ∈ Ioo (0:ℝ) a) :
    x ∈ intrinsicInterior ℝ (Icc (0:ℝ) a) := by
  apply interior_subset_intrinsicInterior
  rwa [interior_Icc]

end Prism.Oma
