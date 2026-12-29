module

public import Prism.Bank

/-!
For certified panels, the boundary segments are exactly the topological
frontier. The winding-number interior agrees with the topological interior.
-/
@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {e : Segment} {z : plane} {t : ℝ} {a b s : Set plane}

theorem panel_closed (hp : CertifiedFace p) : IsClosed {w | panel p w} := by
  have he : {w | panel p w} = closure {w | material p w} :=
    Set.ext (hp.panel_eq)
  rw [he]
  exact isClosed_closure

theorem edge_mem_exterior (hp : CertifiedFace p) (he : e ∈ edgeList p) (h : onEdge e z) :
    z ∈ closure {w | panel p w}ᶜ := by
  have hsub : Ioo (0:ℝ) 1 ⊆ interp e ⁻¹' closure {w | panel p w}ᶜ := by
    intro u hu
    change interp e u ∈ closure _
    rw [mem_closure_iff]
    intro s hs hs'
    obtain ⟨w,⟨hw,h'⟩,hw'⟩ := (both_sides (hp.distinct he) (interp_onEdge e hu)
      (inter_mem (hs.mem_nhds hs') (bank_side hp he hu))).2
    exact ⟨w,hw,fun h'' => hw'.not_ge (h'.2.mp h'')⟩
  have hc := closure_minimal hsub (isClosed_closure.preimage (interp_cont e))
  rw [closure_Ioo zero_ne_one] at hc
  obtain ⟨u,hu,hu',rfl⟩ := h
  exact hc ⟨hu,hu'⟩

theorem interior_panel (hp : CertifiedFace p) :
    interior {z | panel p z} = {z | material p z} := by
  refine Subset.antisymm ?_ (interior_maximal (fun _ hw => Or.inl hw) (material_open p))
  intro w hw
  change material p w
  have h : panel p w := interior_subset hw
  rcases h with h|⟨e,he,h⟩
  · exact h
  · have hh := edge_mem_exterior hp he h
    rw [closure_compl] at hh
    exact (hh hw).elim

theorem frontier_panel (hp : CertifiedFace p) :
    frontier {z | panel p z} = {z | ∃ e ∈ edgeList p, onEdge e z} := by
  rw [(panel_closed hp).frontier_eq,interior_panel hp]
  ext w
  constructor
  · rintro ⟨h,hh⟩
    exact Or.resolve_left h hh
  · rintro ⟨e,he,h⟩
    exact ⟨Or.inr ⟨e,he,h⟩,fun hh => hh.2.1 e he h⟩

theorem frontier_material (hp : CertifiedFace p) :
    frontier {z | material p z} = {z | ∃ e ∈ edgeList p, onEdge e z} := by
  have he : {w | panel p w} = closure {w | material p w} := Set.ext hp.panel_eq
  rw [(material_open p).frontier_eq,←he,←frontier_panel hp,(panel_closed hp).frontier_eq,
    interior_panel hp]

theorem convex_left (e : Segment) : Convex ℝ {w | 0 < side e w} := by
  intro x hx y hy a b ha hb hab
  change 0 < side e x at hx
  change 0 < side e y at hy
  change 0 < side e (a • x + b • y)
  have he : side e (a • x + b • y) = a * side e x + b * side e y := by
    simp only [side,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -(val e.1.1 * val e.2.2 - val e.2.1 * val e.1.2) * hab
  rw [he]
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

/-- If a connected set avoids the edges, one material point puts the
entire set in the open plate. -/
theorem connected_inside (hp : CertifiedFace p) (hc : IsPreconnected s)
    (hoff : ∀ w ∈ s, off (edgeList p) w) (hm : (s ∩ {w | material p w}).Nonempty) :
    s ⊆ {w | material p w} := by
  have ha : Disjoint {w | material p w} {w | panel p w}ᶜ := by
    rw [disjoint_left]
    exact fun _ h h' => h' (Or.inl h)
  refine hc.subset_left_of_subset_union (material_open p) (panel_closed hp).isOpen_compl ha ?_ hm
  intro w hw
  by_cases h : material p w
  · exact Or.inl h
  exact Or.inr (fun hh => h (((panel_iff_not_off p w).mp hh).resolve_right (not_not.mpr (hoff w hw))))

end Prism.Poly
