module

public import Prism.OmaBox

/-! No horizontal edge belongs to the relative interior of any exposed
two-dimensional face. This avoids classifying the exposed faces. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Filter Topology OMA.S_wp_connellys_blooming_conjecture

private theorem extend_from_interior {F : Set Space} {p q : Space}
    (hp : p ∈ intrinsicInterior ℝ F) (hq : q ∈ F) :
    ∃ t : ℝ, 0 < t ∧ t • (p-q) + p ∈ F := by
  obtain ⟨p,hx,rfl⟩ := mem_intrinsicInterior.mp hp
  let f : ℝ → affineSpan ℝ F := fun t =>
    ⟨t • (p.val-q)+p.val,(affineSpan ℝ F).smul_vsub_vadd_mem t p.property
      (subset_affineSpan ℝ F hq) p.property⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    fun_prop
  have hz : f 0 = p := by apply Subtype.ext; simp [f]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), (f t).val ∈ F := by
    have hh : Tendsto f (𝓝 0) (𝓝 p) := hz ▸ hc.continuousAt.tendsto
    exact hh (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,he⟩

private theorem constant_coord {F : Set Space} {p : Space}
    (hp : p ∈ intrinsicInterior ℝ F) (i : Fin 3) {b : ℝ}
    (hc : ∀ w ∈ F, w i ∈ Icc 0 b) (he : p i = 0 ∨ p i = b) :
    ∀ q ∈ F, q i = p i := by
  intro q hq
  obtain ⟨t,ht,hm⟩ := extend_from_interior hp hq
  have h₁ := hc q hq
  have h₂ : t * (p i - q i) + p i ∈ Icc 0 b := hc _ hm
  rcases he with he|he
  · rw [he] at h₂ ⊢
    exact le_antisymm (by nlinarith only [ht,h₂.1]) h₁.1
  · rw [he] at h₂ ⊢
    exact le_antisymm h₁.2 (by nlinarith only [ht,h₂.2])

theorem no_horizontal_edge {h : ℝ} {F : Set Space} {p : Space}
    (hf : IsExposed ℝ (body h) F) (hd : Module.finrank ℝ (vectorSpan ℝ F) = 2)
    (hp : p ∈ intrinsicInterior ℝ F) (hz : p 2 = 0 ∨ p 2 = h)
    (he : (p 0 = 0 ∨ p 0 = 1) ∨ (p 1 = 0 ∨ p 1 = 1)) : False := by
  have hq : ∀ q ∈ F, q 2 = p 2 :=
    constant_coord hp 2 (fun _ hw => (body_mem.mp (hf.subset hw)).2.2) hz
  rcases he with hx|hy
  · have hs : F ⊆ block {p 0} (Icc 0 1) {p 2} := by
      intro q h
      rw [block_mem]
      exact ⟨constant_coord hp 0 (fun _ hw => (body_mem.mp (hf.subset hw)).1) hx _ h,
        (body_mem.mp (hf.subset h)).2.1,hq _ h⟩
    have hk := Submodule.finrank_mono (vectorSpan_mono ℝ hs)
    rw [hd,dim_block (singleton_nonempty _) (nonempty_Icc.mpr zero_le_one)
      (singleton_nonempty _),dim_point,dim_point,dim_range zero_lt_one] at hk
    omega
  · have hs : F ⊆ block (Icc 0 1) {p 1} {p 2} := by
      intro q h
      rw [block_mem]
      exact ⟨(body_mem.mp (hf.subset h)).1,
        constant_coord hp 1 (fun _ hw => (body_mem.mp (hf.subset hw)).2.1) hy _ h,hq _ h⟩
    have hk := Submodule.finrank_mono (vectorSpan_mono ℝ hs)
    rw [hd,dim_block (nonempty_Icc.mpr zero_le_one) (singleton_nonempty _)
      (singleton_nonempty _),dim_point,dim_point,dim_range zero_lt_one] at hk
    omega

end Prism.Oma
