module

public import Prism.PanelConnected

/-! The closed plates are path connected and the open plates are the
connected components obtained by deleting the cuts from the open caps. -/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {z : plane}

private theorem edge_to_material (hp : CertifiedFace p) {e : Segment} (he : e ∈ edgeList p)
    (hz : onEdge e z) : ∃ x, material p x ∧ JoinedIn {w | panel p w} z x := by
  let m := interp e (1/2)
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hh : JoinedIn {w | panel p w} z m := by
    have hc : IsPathConnected {w | onEdge e w} := by
      have hh' : {w | onEdge e w} = interp e '' Icc 0 1 := by
        ext w
        constructor
        · rintro ⟨u,h,k,rfl⟩
          exact ⟨u,⟨h,k⟩,rfl⟩
        · rintro ⟨u,⟨h,k⟩,rfl⟩
          exact ⟨u,h,k,rfl⟩
      rw [hh']
      exact ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,left_mem_Icc.mpr zero_le_one⟩).image
        (interp_cont _)
    exact (hc.joinedIn _ hz m (interp_onEdge _ ht)).mono
      (fun _ hw => Or.inr ⟨_,he,hw⟩)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (bank_side hp he ht)
  obtain ⟨x,hx,hx'⟩ := (both_sides (hp.distinct he) (interp_onEdge _ ht)
    (Metric.ball_mem_nhds _ hr)).1
  refine ⟨x,(hr' hx).1.mpr hx',hh.trans ?_⟩
  apply JoinedIn.ofLine (blend_cont m x).continuousOn (blend_zero _ _) (blend_one _ _)
  rintro _ ⟨u,hu,rfl⟩
  refine (hr' (blend_mem (convex_ball _ _) (Metric.mem_ball_self hr) hx hu)).2.mpr ?_
  rw [blend_side,on_zero (interp_onEdge _ ht),mul_zero,zero_add]
  exact mul_nonneg hu.1 hx'.le

theorem CertifiedFace.closed_pathConnected (hp : CertifiedFace p) :
    IsPathConnected {w | panel p w} := by
  have hi : {w | material p w} ⊆ {w | panel p w} := fun _ h => Or.inl h
  have h (z) (hz : panel p z) : ∃ x, material p x ∧ JoinedIn {w | panel p w} z x := by
    rcases hz with hm|⟨_,he,hz⟩
    · exact ⟨z,hm,JoinedIn.refl (Or.inl hm)⟩
    exact edge_to_material hp he hz
  refine isPathConnected_iff.mpr ⟨hp.closed_connected.1,fun x hx y hy => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h x hx
  obtain ⟨v,hv,hv'⟩ := h y hy
  exact hu'.trans (((hp.pathConnected.joinedIn u hu v hv).mono hi).trans hv'.symm)

theorem panel_component {s : Set plane} (hp : CertifiedFace p)
    (hz : material p z) (hs : {w | material p w} ⊆ s)
    (hoff : ∀ w ∈ s, off (edgeList p) w) :
    connectedComponentIn s z = {w | material p w} := by
  have h := hp.preconnected.subset_connectedComponentIn hz hs
  refine Subset.antisymm ?_ h
  exact connected_inside hp isPreconnected_connectedComponentIn
    (fun w hw => hoff w (connectedComponentIn_subset _ _ hw)) ⟨z,h hz,hz⟩

theorem upper_component {i : Side} (hz : material (U i) z) :
    connectedComponentIn {w | square w ∧ awayUpper w} z = {w | material (U i) w} :=
  panel_component (upper_certified i) hz
    (fun _ h => ⟨h.1,material_awayUpper h⟩)
    (fun _ hw => upper_off hw.1 hw.2 _)

theorem lower_component {j : Option Side} (hz : material (lowerPiece j) z) :
    connectedComponentIn {w | square w ∧ awayLower w} z = {w | material (lowerPiece j) w} :=
  panel_component (lower_certified j) hz
    (fun _ h => ⟨h.1,material_awayLower h⟩)
    (fun _ hw => lower_off hw.1 hw.2 _)

end Prism.Poly
