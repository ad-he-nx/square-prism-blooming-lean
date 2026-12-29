module

public import Prism.Subdivision

/-!
The half-open horizontal ray convention can jump at vertices.
The adjustment below subtracts the difference of two vertex terms.
It cancels on the boundary of any polygon, and the adjusted term
for a single edge is locally constant away from that edge.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

def interp (e : Segment) (t : ℝ) : plane :=
  ((1-t)*val e.1.1 + t*val e.2.1, (1-t)*val e.1.2 + t*val e.2.2)

theorem interp_cont (e : Segment) : Continuous (interp e) := by
  unfold interp
  fun_prop

theorem edge_closed (e : Segment) : IsClosed {z | onEdge e z} := by
  have h : {z | onEdge e z} = interp e '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨t, h₁, h₂, rfl⟩
      exact ⟨t, ⟨h₁,h₂⟩, rfl⟩
    · rintro ⟨t, ⟨h₁,h₂⟩, rfl⟩
      exact ⟨t, h₁, h₂, rfl⟩
  rw [h]
  exact (isCompact_Icc.image (interp_cont e)).isClosed

theorem off_near {es : List Segment} {z : plane} (h : off es z) :
    ∀ᶠ w in 𝓝 z, off es w := by
  exact es.finite_toSet.eventually_all.mpr
    (fun e he => (edge_closed e).isOpen_compl.mem_nhds (h e he))

def short (v : Vertex) (z w : plane) : ℤ :=
  if z.1 < val v.1 then step v w - step v z else 0

def corrected (e : Segment) (z w : plane) : ℤ :=
  crossing e w + (-short e.2 z w - -short e.1 z w)

theorem corrected_sum (p : Polygon) (z w : plane) :
    ((edgeList p).map (fun e => corrected e z w)).sum = winding p w := by
  unfold corrected winding
  rw [List.sum_map_add]
  rw [boundary_sum p (fun v => -short v z w), add_zero]

private theorem ratio_bounds {a b x : ℝ} (hd : b-a ≠ 0)
    (hx : (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) :
    0 ≤ (x-a)/(b-a) ∧ (x-a)/(b-a) ≤ 1 := by
  rcases hx with ⟨h,k⟩|⟨h,k⟩
  · have hh := lt_of_le_of_ne (sub_nonneg.mpr (h.trans k)) hd.symm
    exact ⟨div_nonneg (sub_nonneg.mpr h) hh.le,
      (div_le_one hh).mpr (by linarith)⟩
  · have hh := lt_of_le_of_ne (sub_nonpos.mpr (h.trans k)) hd
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr k) hh.le,
      (div_le_iff_of_neg hh).mpr (by linarith)⟩

private theorem along {a b x : ℝ} (hd : b-a ≠ 0) :
    x = (1-(x-a)/(b-a))*a + (x-a)/(b-a)*b := by
  field_simp
  ring

theorem on_horizontal {e : Segment} {z : plane} (ha : z.2 = val e.1.2)
    (hb : z.2 = val e.2.2)
    (hx : (val e.1.1 ≤ z.1 ∧ z.1 ≤ val e.2.1) ∨ (val e.2.1 ≤ z.1 ∧ z.1 ≤ val e.1.1)) :
    onEdge e z := by
  by_cases hd : val e.2.1 - val e.1.1 = 0
  · have hh : z.1 = val e.1.1 := by rcases hx with ⟨_,_⟩|⟨_,_⟩ <;> linarith
    exact ⟨0, le_rfl, zero_le_one, Prod.ext (by simpa using hh) (by simpa using ha)⟩
  obtain ⟨h,k⟩ := ratio_bounds hd hx
  refine ⟨_, h, k, Prod.ext (along hd) ?_⟩
  simp only [←ha, ←hb]
  ring

theorem on_sloping {e : Segment} {z : plane} (hd : val e.2.2 - val e.1.2 ≠ 0)
    (hs : side e z = 0)
    (hy : (val e.1.2 ≤ z.2 ∧ z.2 ≤ val e.2.2) ∨ (val e.2.2 ≤ z.2 ∧ z.2 ≤ val e.1.2)) :
    onEdge e z := by
  obtain ⟨h,k⟩ := ratio_bounds hd hy
  refine ⟨_, h, k, Prod.ext ?_ (along hd)⟩
  simp only []
  field_simp
  unfold side at hs
  linarith

private theorem step_near (v : Vertex) {z : plane} (h : z.2 ≠ val v.2) :
    ∀ᶠ w in 𝓝 z, step v w = step v z := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const h] with w hw
    simp [step, hw, h]
  · filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt h] with w hw
    simp [step, hw.not_gt, h.not_gt]

private theorem short_zero (v : Vertex) {z : plane} (h : z.2 ≠ val v.2) :
    ∀ᶠ w in 𝓝 z, short v z w = 0 := by
  filter_upwards [step_near v h] with w hw
  simp [short,hw]

private theorem short_pos (v : Vertex) {z : plane} (h : z.2 = val v.2 → z.1 < val v.1) :
    ∀ᶠ w in 𝓝 z, short v z w = step v w - step v z := by
  by_cases hs : z.2 = val v.2
  · exact Eventually.of_forall (fun _ => ite_eq_left (h hs))
  filter_upwards [short_zero v hs, step_near v hs] with w hw hw'
  rw [hw,hw',sub_self]

private theorem short_neg (v : Vertex) {z : plane} (h : z.2 = val v.2 → val v.1 < z.1) :
    ∀ᶠ w in 𝓝 z, short v z w = 0 := by
  by_cases hs : z.2 = val v.2
  · exact Eventually.of_forall (fun _ => ite_eq_right (h hs).not_gt)
  exact short_zero _ hs

private theorem outside {x a b : ℝ} (h : ¬((a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a))) :
    (x < a ∧ x < b) ∨ (a < x ∧ b < x) := by
  by_cases k : x < a
  · exact Or.inl ⟨k,lt_of_not_ge (fun m => h (Or.inr ⟨m,k.le⟩))⟩
  have k' := lt_of_not_ge (fun m => h (Or.inl ⟨le_of_not_gt k,m⟩))
  exact Or.inr ⟨lt_of_not_ge (fun m => h (Or.inr ⟨k'.le,m⟩)),k'⟩

private theorem flat_near {e : Segment} {z : plane} (hd : val e.2.2 - val e.1.2 = 0)
    (hz : ¬onEdge e z) : ∀ᶠ w in 𝓝 z, corrected e z w = crossing e z := by
  have he := sub_eq_zero.mp hd
  by_cases ha : z.2 = val e.1.2
  · have hb := ha.trans he.symm
    have H := outside (fun h => hz (on_horizontal ha hb h))
    refine Eventually.of_forall (fun w => ?_)
    rcases H with ⟨ha',hb'⟩|⟨ha',hb'⟩
    · simp [corrected,crossing,short,step,he,ha',hb']
    · simp [corrected,crossing,short,hd,ha'.not_gt,hb'.not_gt]
  · have hb : z.2 ≠ val e.2.2 := fun h => ha (h.trans he)
    filter_upwards [short_zero e.1 ha, short_zero e.2 hb] with w h₁ h₂
    simp [corrected,crossing,h₁,h₂,hd]

def signedSide (e : Segment) (z : plane) : ℝ :=
  (val e.2.2-val e.1.2)*side e z

theorem signedSide_cont (e : Segment) : Continuous (signedSide e) := by
  unfold signedSide side
  fun_prop

theorem side_pt₁ (e : Segment) {z : plane} (h : z.2 = val e.1.2) :
    signedSide e z = (val e.2.2 - val e.1.2)^2 * (val e.1.1 - z.1) := by
  unfold signedSide side
  rw [h]
  ring

theorem side_pt₂ (e : Segment) {z : plane} (h : z.2 = val e.2.2) :
    signedSide e z = (val e.2.2 - val e.1.2)^2 * (val e.2.1 - z.1) := by
  unfold signedSide side
  rw [h]
  ring

private theorem eq_near {e : Segment} {z : plane}
    (hd : val e.2.2 - val e.1.2 ≠ 0) (hz : ¬onEdge e z) (hs : signedSide e z = 0) :
    ∀ᶠ w in 𝓝 z, corrected e z w = crossing e z := by
  have hv := on_sloping (z := z) hd ((mul_eq_zero.mp hs).resolve_left hd)
  have he := outside (fun h => hz (hv h))
  have h₁ : z.2 ≠ val e.1.2 := he.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have h₂ : z.2 ≠ val e.2.2 := he.elim (fun h => h.2.ne) (fun h => h.2.ne')
  have heq : step e.2 z = step e.1 z := by
    rcases he with ⟨h,k⟩|⟨h,k⟩
    · simp [step,h,k]
    · simp [step,h.not_gt,k.not_gt]
  filter_upwards [step_near _ h₁,step_near _ h₂] with w h k
  simp [corrected,crossing,short,h,k,heq]

theorem corrected_near {e : Segment} {z : plane} (hz : ¬onEdge e z) :
    ∀ᶠ w in 𝓝 z, corrected e z w = crossing e z := by
  by_cases hd : val e.2.2 - val e.1.2 = 0
  · exact flat_near hd hz
  have hd' := sq_pos_of_ne_zero hd
  rcases lt_trichotomy 0 (signedSide e z) with hs|hs|hs
  · have h₁ := short_pos e.1 (z := z) (fun h =>
      sub_pos.mp (pos_of_mul_pos_right (hs.trans_eq (side_pt₁ e h)) hd'.le))
    have h₂ := short_pos e.2 (z := z) (fun h =>
      sub_pos.mp (pos_of_mul_pos_right (hs.trans_eq (side_pt₂ e h)) hd'.le))
    filter_upwards [h₁,h₂,continuousAt_const.eventually_lt (signedSide_cont e).continuousAt hs]
      with w hw₁ hw₂ hw
    unfold signedSide at hs hw
    simp only [corrected,crossing,hs,hw,hw₁,hw₂,ite_true]
    ring
  · exact eq_near hd hz hs.symm
  · have h₁ := short_neg e.1 (z := z) (fun h =>
      sub_neg.mp (neg_of_mul_neg_right ((side_pt₁ e h).symm.trans_lt hs) hd'.le))
    have h₂ := short_neg e.2 (z := z) (fun h =>
      sub_neg.mp (neg_of_mul_neg_right ((side_pt₂ e h).symm.trans_lt hs) hd'.le))
    filter_upwards [h₁,h₂,(signedSide_cont e).continuousAt.eventually_lt continuousAt_const hs]
      with w hw₁ hw₂ hw
    unfold signedSide at hs hw
    simp [corrected,crossing,hs.not_gt,hw.not_gt,hw₁,hw₂]

theorem winding_near {p : Polygon} {z : plane} (h : off (edgeList p) z) :
    ∀ᶠ w in 𝓝 z, winding p w = winding p z := by
  have ha : ∀ᶠ w in 𝓝 z, ∀ e ∈ edgeList p, corrected e z w = crossing e z :=
    (edgeList p).finite_toSet.eventually_all.mpr (fun e he => corrected_near (h e he))
  filter_upwards [ha] with w hw
  rw [←corrected_sum p z w]
  exact congrArg List.sum (List.map_congr_left hw)

theorem material_open (p : Polygon) : IsOpen {z | material p z} := by
  have s : IsOpen {z | square z} := by
    have H : {z | square z} = (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1) := by
      ext z
      simp only [square,mem_ofPred_eq,mem_prod,mem_Ioo,and_assoc]
    rw [H]
    exact isOpen_Ioo.prod isOpen_Ioo
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz,h,hz'⟩
  filter_upwards [s.mem_nhds hz,off_near (es := edgeList p) h,winding_near (p := p) h]
    with w hw₁ hw₂ hw₃
  exact ⟨hw₁,hw₂,hw₃.trans hz'⟩

end Prism.Poly
