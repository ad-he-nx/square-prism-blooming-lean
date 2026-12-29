module

public import Prism.EdgeJump

/-!
Each closed panel is exactly the closure of its open material.
Every side of a plate is approached by plate points on the left,
and its right-hand side locally lies outside the closed panel.
-/
@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {e : Segment} {z : plane} {t : ℝ}

structure CertifiedFace (p : Polygon) : Prop extends ProperFace p where
  bound : ∀ {w}, square w → 0 ≤ winding p w ∧ winding p w ≤ 1

theorem upper_certified (i : Side) : CertifiedFace (U i) := by
  refine ⟨upper_face i, fun {w} hw => ⟨upper_nonneg i hw, ?_⟩⟩
  have H := totalUpper hw
  have a := upper_nonneg even₀ hw
  have b := upper_nonneg odd₀ hw
  have c := upper_nonneg even₁ hw
  have d := upper_nonneg odd₁ hw
  simp only [even₀,even₁,odd₀,odd₁] at H a b c d
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> omega

theorem lower_certified (j : Option Side) : CertifiedFace (lowerPiece j) := by
  have hp : ProperFace (lowerPiece j) := by
    cases j with
    | none => exact root_face
    | some i => exact leaf_face i
  refine ⟨hp, fun {w} hw => ?_⟩
  have H := totalLower hw
  have a := lower_nonneg even₀ hw
  have b := lower_nonneg odd₀ hw
  have c := lower_nonneg even₁ hw
  have d := lower_nonneg odd₁ hw
  have e := root_nonneg hw
  simp only [even₀,even₁,odd₀,odd₁] at H a b c d
  cases j with
  | none => simp only [lowerPiece]; omega
  | some i =>
    rcases i with ⟨u,v⟩
    simp only [lowerPiece]
    cases u <;> cases v <;> omega

theorem CertifiedFace.bounded (hp : CertifiedFace p) (h : off (edgeList p) z) :
    0 ≤ winding p z ∧ winding p z ≤ 1 := by
  by_cases hw : winding p z = 0
  · simp [hw]
  exact hp.bound (square_of_winding hp.toProperFace h hw)

theorem panel_iff_not_off (p : Polygon) (z : plane) :
    panel p z ↔ material p z ∨ ¬ off (edgeList p) z := by
  simp [panel,off]

theorem material_iff_winding (hp : ProperFace p) (h : off (edgeList p) z) :
    material p z ↔ winding p z = 1 :=
  ⟨fun hm => hm.2.2, fun hw => ⟨square_of_winding hp h (by omega),h,hw⟩⟩

theorem bank_side (hp : CertifiedFace p) (he : e ∈ edgeList p) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 (interp e t),
      (material p w ↔ 0 < side e w) ∧ (panel p w ↔ 0 ≤ side e w) := by
  obtain ⟨k,hk⟩ := winding_jump hp.toProperFace he ht
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := both_sides (hp.distinct he) (interp_onEdge _ ht) hk
  have ha'' := hp.bounded (ha.1.mpr ha'.ne')
  have hb'' := hp.bounded (hb.1.mpr hb'.ne)
  have heqa := ha.2.1 ha'
  have heqb := hb.2.2 hb'
  have hz : k = 0 := by omega
  filter_upwards [hk] with w hw
  rw [panel_iff_not_off]
  have hm : material p w ↔ 0 < side e w := by
    constructor
    · intro h
      have h' := (hw.1.mp h.2.1)
      rcases lt_or_gt_of_ne h' with hlt|hlt
      · have ht' := hw.2.2 hlt
        have h'' := h.2.2
        omega
      exact hlt
    · intro h
      rw [material_iff_winding hp.toProperFace (hw.1.mpr h.ne')]
      rw [hw.2.1 h,hz,zero_add]
  rw [hm,hw.1,not_ne_iff]
  exact ⟨Iff.rfl,by rw [le_iff_lt_or_eq,eq_comm]⟩

theorem edge_mem_closure (hp : CertifiedFace p) (he : e ∈ edgeList p) (h : onEdge e z) :
    z ∈ closure {w | material p w} := by
  have hsub : Ioo (0:ℝ) 1 ⊆ interp e ⁻¹' closure {w | material p w} := by
    intro u hu
    change interp e u ∈ closure _
    rw [mem_closure_iff]
    intro s hs hs'
    obtain ⟨w,⟨hw,h'⟩,hw'⟩ := (both_sides (hp.distinct he) (interp_onEdge e hu)
      (inter_mem (hs.mem_nhds hs') (bank_side hp he hu))).1
    exact ⟨w,hw,h'.1.mpr hw'⟩
  have hc := closure_minimal hsub (isClosed_closure.preimage (interp_cont e))
  rw [closure_Ioo zero_ne_one] at hc
  obtain ⟨u,hu,hu',rfl⟩ := h
  exact hc ⟨hu,hu'⟩

theorem CertifiedFace.panel_eq (hp : CertifiedFace p) (z : plane) :
    panel p z ↔ z ∈ closure {w | material p w} := by
  constructor
  · rintro (h|⟨_,he,h⟩)
    · exact subset_closure h
    · exact edge_mem_closure hp he h
  · intro h
    rw [panel_iff_not_off]
    by_cases hz : off (edgeList p) z
    · left
      obtain ⟨w,hw,hm⟩ := frequently_iff.mp (mem_closure_iff_frequently.mp h) (winding_near hz)
      exact (material_iff_winding hp.toProperFace hz).mpr (hw.symm.trans hm.2.2)
    exact Or.inr hz

theorem upper_panel (i : Side) (z : plane) :
    panel (U i) z ↔ z ∈ closure {w | material (U i) w} :=
  (upper_certified i).panel_eq z

theorem lower_panel (j : Option Side) (z : plane) :
    panel (lowerPiece j) z ↔ z ∈ closure {w | material (lowerPiece j) w} :=
  (lower_certified j).panel_eq z

theorem leaf_panel (i : Side) (z : plane) :
    panel (L i) z ↔ z ∈ closure {w | material (L i) w} :=
  lower_panel (some i) z

theorem root_panel (z : plane) : panel root z ↔ z ∈ closure {w | material root w} :=
  lower_panel none z

theorem upper_unique {i j : Side} (hi : material (U i) z) (hj : panel (U j) z) :
    i = j := by
  obtain ⟨_,hw,hw'⟩ := mem_closure_iff.mp ((upper_panel j z).mp hj)
    _ (material_open (U i)) hi
  exact avoid_upper_overlap hw hw'

theorem lower_unique {i j : Option Side} (hi : material (lowerPiece i) z)
    (hj : panel (lowerPiece j) z) : i = j := by
  obtain ⟨_,hw,hw'⟩ := mem_closure_iff.mp ((lower_panel j z).mp hj)
    _ (material_open (lowerPiece i)) hi
  exact avoid_lower_overlap hw hw'

theorem material_awayLower {i : Option Side} (h : material (lowerPiece i) z) : awayLower z := by
  intro j
  have hoff : off (edgeList (lowerPiece (some j))) z := by
    by_contra hn
    have hij := lower_unique h ((panel_iff_not_off _ z).mpr (Or.inr hn))
    rw [← hij] at hn
    exact hn h.2.1
  rw [lowerPiece,lower_edges] at hoff
  apply off_chain.mp
  split at hoff
  · exact (off_append.mp hoff).2
  · exact (off_append.mp hoff).1

theorem material_awayUpper {i : Side} (h : material (U i) z) : awayUpper z := by
  have hoff (j : Side) : off (edgeList (U j)) z := by
    by_contra hn
    have hij := upper_unique h ((panel_iff_not_off _ z).mpr (Or.inr hn))
    rw [← hij] at hn
    exact hn h.2.1
  refine ⟨?_,fun b => ?_⟩
  · have hh := hoff (false,true)
    rw [upper_odd_edges,off_append,off_append,off_append] at hh
    simpa [off_chain,off_backwards] using hh.1.1.1
  · have hh := hoff (b,false)
    rw [upper_even_edges,off_append,off_append] at hh
    exact off_chain.mp hh.1.2

theorem lower_exact :
    {z | square z ∧ awayLower z} = ⋃ i, {z | material (lowerPiece i) z} := by
  ext w
  rw [mem_iUnion]
  exact ⟨fun h => (lower_partition h.1 h.2).exists,by
    rintro ⟨i,hi⟩
    exact ⟨hi.1,material_awayLower hi⟩⟩

theorem upper_exact :
    {z | square z ∧ awayUpper z} = ⋃ i, {z | material (U i) z} := by
  ext w
  rw [mem_iUnion]
  exact ⟨fun h => (upper_partition h.1 h.2).exists,by
    rintro ⟨i,hi⟩
    exact ⟨hi.1,material_awayUpper hi⟩⟩

end Prism.Poly
