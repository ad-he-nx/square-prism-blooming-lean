module

public import Prism.Sheet
public import Prism.LocalWinding

/-! A polygon in the box has winding number zero outside that box. -/
@[expose] public noncomputable section
namespace Prism.Poly
open Set Filter Topology

variable {p : Polygon} {z : plane} {e : Segment}

theorem firsts (p : Polygon) : (edgeList p).map Prod.fst = p := by
  cases p with
  | nil => rfl
  | cons a xs => exact List.map_fst_zip (by simp)

theorem ProperFace.edge_nodup (hp : ProperFace p) : (edgeList p).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [firsts]
  exact hp.nodup

theorem ends_mem (he : e ∈ edgeList p) : e.1 ∈ p ∧ e.2 ∈ p := by
  have ha : e.1 ∈ p := by
    rw [← firsts p]
    exact List.mem_map.mpr ⟨_,he,rfl⟩
  refine ⟨ha,?_⟩
  cases p with
  | nil => simp at ha
  | cons a xs =>
    have hv := (List.of_mem_zip he).2
    simpa [or_comm] using hv

theorem ProperFace.bounds (hp : ProperFace p) (he : e ∈ edgeList p) :
    gridBox (point e.1) ∧ gridBox (point e.2) :=
  ⟨hp.vertices _ (ends_mem he).1, hp.vertices _ (ends_mem he).2⟩

private theorem aff_range {a b t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ 1 :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha.1) (mul_nonneg ht hb.1),
    by linarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hb.2 ht]⟩

theorem edge_gridBox (hp : ProperFace p) (he : e ∈ edgeList p) (h : onEdge e z) : gridBox z := by
  obtain ⟨ha,hb⟩ := hp.bounds he
  obtain ⟨t,ht,ht',rfl⟩ := h
  have hx := aff_range ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ ht ht'
  exact ⟨hx.1,hx.2,aff_range ha.2.2 hb.2.2 ht ht'⟩

theorem panel_gridBox (hp : ProperFace p) (h : panel p z) : gridBox z := by
  rcases h with ⟨⟨a,b,c,d⟩,_⟩|⟨_,he,h⟩
  · exact ⟨a.le,b.le,c.le,d.le⟩
  · exact edge_gridBox hp he h

theorem gridBox_eq : {w | gridBox w} = (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1) := by
  ext w
  simp only [gridBox,mem_ofPred_eq,mem_prod,mem_Icc,and_assoc]

theorem closure_gridBox (h : z ∈ closure {w | material p w}) : gridBox z := by
  have hc : IsClosed {w | gridBox w} := by
    rw [gridBox_eq]
    exact isClosed_Icc.prod isClosed_Icc
  apply closure_minimal _ hc h
  rintro w ⟨⟨a,b,c,d⟩,_⟩
  exact ⟨a.le,b.le,c.le,d.le⟩

theorem outside_winding (hp : ProperFace p) (hz : ¬gridBox z) : winding p z = 0 := by
  have zero : (∀ e ∈ edgeList p, crossing e z = 0) → winding p z = 0 := by
    intro h
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
    exact h f hf
  unfold gridBox at hz
  by_cases hw : z.1 < 0
  · rw [← boundary_sum p (fun v => step v z)]
    apply congrArg List.sum
    refine List.map_congr_left (fun f hf => ?_)
    obtain ⟨h,k⟩ := hp.bounds hf
    exact (side_of_box f z).2 (hw.trans_le h.1) (hw.trans_le k.1)
  apply zero
  intro f hf
  obtain ⟨h,k⟩ := hp.bounds hf
  by_cases he : 1 < z.1
  · exact (side_of_box f z).1 (h.2.1.trans_lt he) (k.2.1.trans_lt he)
  by_cases hs : z.2 < 0
  · have hs₁ : z.2 < val f.1.2 := hs.trans_le h.2.2.1
    have hs₂ : z.2 < val f.2.2 := hs.trans_le k.2.2.1
    simp [crossing,step,hs₁,hs₂]
  have hn : 1 < z.2 :=
    lt_of_not_ge (fun m => hz ⟨le_of_not_gt hw,le_of_not_gt he,le_of_not_gt hs,m⟩)
  have hn₁ : val f.1.2 < z.2 := h.2.2.2.trans_lt hn
  have hn₂ : val f.2.2 < z.2 := k.2.2.2.trans_lt hn
  simp [crossing,step,hn₁.not_gt,hn₂.not_gt]

theorem square_of_winding (hp : ProperFace p) (h : off (edgeList p) z)
    (hw : winding p z ≠ 0) : square z := by
  have hi : z ∈ interior {w | gridBox w} := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [winding_near h] with w hw'
    by_contra hb
    exact hw (hw'.symm.trans (outside_winding hp hb))
  rw [gridBox_eq,interior_prod_eq,interior_Icc] at hi
  exact ⟨hi.1.1,hi.1.2,hi.2⟩

end Prism.Poly
