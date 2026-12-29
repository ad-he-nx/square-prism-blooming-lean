module

public import Prism.EdgeBox

/-! Winding number jumps by one on crossing from right to left
at any internal point of a directed polygon edge. -/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {e : Segment} {z : plane} {t : ℝ}

private theorem next_distinct {a b : Vertex} {xs : Polygon} (h : (a :: (xs ++ [b])).Nodup)
    (he : e ∈ List.zip (a::xs) (xs ++ [b])) : e.1 ≠ e.2 := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append,List.zip_cons_cons,List.zip_nil_left,List.mem_singleton] at he
    rw [he]
    simpa using h
  | cons c xs ih =>
    simp only [List.cons_append,List.zip_cons_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact fun he => (List.nodup_cons.mp h).1 (List.mem_cons.mpr (Or.inl he))
    exact ih (List.nodup_cons.mp h).2 he

theorem ProperFace.distinct (hp : ProperFace p) (he : e ∈ edgeList p) : e.1 ≠ e.2 := by
  have hn := hp.nodup
  have hl := hp.length
  match p with
  | [] => simp at hl
  | [_] => simp at hl
  | a::b::xs =>
    simp only [edgeList,List.cons_append,List.zip_cons_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact fun h => (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl h))
    exact next_distinct ((List.nodup_append_comm (l₁ := [a]) (l₂ := b::xs)).mp hn) he

theorem point_inj {a b : Vertex} (h : point a = point b) : a = b := by
  have hv : Function.Injective val := by
    intro x y he
    rcases lt_trichotomy x y with h|h|h
    · exact ((val_lt h).ne he).elim
    · exact h
    · exact ((val_lt h).ne he.symm).elim
  exact Prod.ext (hv (congrArg Prod.fst h)) (hv (congrArg Prod.snd h))

private theorem strict_between {a b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : a < b) :
    a < (1-t)*a+t*b ∧ (1-t)*a+t*b < b :=
  ⟨by linarith only [mul_lt_mul_of_pos_left h ht.1],
    by linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr ht.2)]⟩

private theorem between_coords {a b : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : a ≠ b) :
    (a < (1-t)*a+t*b ∧ (1-t)*a+t*b < b) ∨ (b < (1-t)*a+t*b ∧ (1-t)*a+t*b < a) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact Or.inl (strict_between ht h)
  · exact Or.inr ⟨by linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr ht.2)],
      by linarith only [mul_lt_mul_of_pos_left h ht.1]⟩

theorem interp_internal (he : e.1 ≠ e.2) (ht : t ∈ Ioo (0:ℝ) 1) :
    interp e t ≠ point e.1 ∧ interp e t ≠ point e.2 := by
  by_cases hx : val e.1.1 = val e.2.1
  · have hy : val e.1.2 ≠ val e.2.2 := fun h => he (point_inj (Prod.ext hx h))
    rcases between_coords ht hy with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨fun heq => h.ne' (congrArg Prod.snd heq),fun heq => k.ne (congrArg Prod.snd heq)⟩
    · exact ⟨fun heq => k.ne (congrArg Prod.snd heq),fun heq => h.ne' (congrArg Prod.snd heq)⟩
  rcases between_coords ht hx with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨fun heq => h.ne' (congrArg Prod.fst heq),fun heq => k.ne (congrArg Prod.fst heq)⟩
  · exact ⟨fun heq => k.ne (congrArg Prod.fst heq),fun heq => h.ne' (congrArg Prod.fst heq)⟩

theorem on_zero (h : onEdge e z) : side e z = 0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  unfold side
  simp only []
  ring

theorem interp_onEdge (e : Segment) (ht : t ∈ Ioo (0:ℝ) 1) : onEdge e (interp e t) :=
  ⟨t,ht.1.le,ht.2.le,rfl⟩

theorem ProperFace.clear (hp : ProperFace p) (he : e ∈ edgeList p)
    (ht : t ∈ Ioo (0:ℝ) 1) : off ((edgeList p).erase e) (interp e t) := by
  have ⟨h₁,h₂⟩ := interp_internal (hp.distinct he) ht
  intro f hf hf'
  rcases hp.regular e he f (List.mem_of_mem_erase hf) _
      (interp_onEdge e ht) hf' with rfl|⟨_,h⟩|⟨ha,h⟩
  · exact (List.nodup_cons.mp ((List.perm_cons_erase he).nodup_iff.mp hp.edge_nodup)).1 hf
  · exact h₂ h
  · exact h₁ (h.trans (congrArg point ha))

private def rise (e : Segment) (z : plane) (k : ℤ) (w : plane) : Prop :=
  (side e w = 0 → onEdge e w) ∧
  (0 < side e w → corrected e z w = k + 1) ∧ (side e w < 0 → corrected e z w = k)

private theorem flat_rise (ha : z.2 = val e.1.2) (hb : z.2 = val e.2.2)
    (hx : (val e.1.1 < z.1 ∧ z.1 < val e.2.1) ∨ (val e.2.1 < z.1 ∧ z.1 < val e.1.1)) :
    ∃ k, ∀ᶠ w in 𝓝 z, rise e z k w := by
  have he := hb.symm.trans ha
  have hs (w : plane) : side e w = (val e.2.1 - val e.1.1) * (w.2 - val e.1.2) := by
    unfold side
    rw [he]
    ring
  rcases hx with ⟨hl,hr⟩|⟨hl,hr⟩
  · have hd := sub_pos.mpr (hl.trans hr)
    refine ⟨-1,?_⟩
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hl,
      continuous_fst.continuousAt.eventually_lt continuousAt_const hr] with w hw₁ hw₂
    unfold rise
    rw [hs]
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne')
      exact on_horizontal h' (h'.trans he.symm) (Or.inl ⟨hw₁.le,hw₂.le⟩)
    · have h' := sub_pos.mp (pos_of_mul_pos_right h hd.le)
      simp [corrected,crossing,short,step,he,ha,hl.not_gt,hr,h'.not_gt]
    · have h' := sub_neg.mp (neg_of_mul_neg_right h hd.le)
      simp [corrected,crossing,short,step,he,ha,hl.not_gt,hr,h']
  · have hd := sub_neg.mpr (hl.trans hr)
    refine ⟨0,?_⟩
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hl,
      continuous_fst.continuousAt.eventually_lt continuousAt_const hr] with w hw₁ hw₂
    unfold rise
    rw [hs]
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne)
      exact on_horizontal h' (h'.trans he.symm) (Or.inr ⟨hw₁.le,hw₂.le⟩)
    · have h' := sub_neg.mp (neg_of_mul_pos_right h hd.le)
      simp [corrected,crossing,short,step,he,ha,hl.not_gt,hr,h']
    · have h' := sub_pos.mp (pos_of_mul_neg_right h hd.le)
      simp [corrected,crossing,short,step,he,ha,hl.not_gt,hr,h'.not_gt]

private theorem sloped_rise
    (hy : (val e.1.2 < z.2 ∧ z.2 < val e.2.2) ∨ (val e.2.2 < z.2 ∧ z.2 < val e.1.2)) :
    ∃ k, ∀ᶠ w in 𝓝 z, rise e z k w := by
  rcases hy with ⟨hl,hr⟩|⟨hl,hr⟩
  · have hd := sub_pos.mpr (hl.trans hr)
    refine ⟨0,?_⟩
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hl,
      continuous_snd.continuousAt.eventually_lt continuousAt_const hr] with w hw₁ hw₂
    refine ⟨fun h => on_sloping hd.ne' h (Or.inl ⟨hw₁.le,hw₂.le⟩),fun h => ?_,fun h => ?_⟩
    · simp [corrected,crossing,short,step,hl.not_gt,hr,hw₁.not_gt,hw₂,mul_pos hd h]
    · simp [corrected,crossing,short,step,hl.not_gt,hr,hw₁.not_gt,hw₂,
        (mul_neg_of_pos_of_neg hd h).not_gt]
  · have hd := sub_neg.mpr (hl.trans hr)
    refine ⟨-1,?_⟩
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt hl,
      continuous_snd.continuousAt.eventually_lt continuousAt_const hr] with w hw₁ hw₂
    refine ⟨fun h => on_sloping hd.ne h (Or.inr ⟨hw₁.le,hw₂.le⟩),fun h => ?_,fun h => ?_⟩
    · simp [corrected,crossing,short,step,hl.not_gt,hr,hw₁.not_gt,hw₂,
        (mul_neg_of_neg_of_pos hd h).not_gt]
    · simp [corrected,crossing,short,step,hl.not_gt,hr,hw₁.not_gt,hw₂,
        mul_pos_of_neg_of_neg hd h]

private theorem edge_rise (he : e.1 ≠ e.2) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ k, ∀ᶠ w in 𝓝 (interp e t), rise e (interp e t) k w := by
  by_cases hy : val e.1.2 = val e.2.2
  · have hx : val e.1.1 ≠ val e.2.1 := fun h => he (point_inj (Prod.ext h hy))
    have ha : (interp e t).2 = val e.1.2 := by simp only [interp,hy]; ring
    exact flat_rise ha (ha.trans hy) (between_coords ht hx)
  exact sloped_rise (between_coords ht hy)

theorem winding_jump (hp : ProperFace p) (he : e ∈ edgeList p) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℤ, ∀ᶠ w in 𝓝 (interp e t),
      (off (edgeList p) w ↔ side e w ≠ 0) ∧
      (0 < side e w → winding p w = k + 1) ∧ (side e w < 0 → winding p w = k) := by
  obtain ⟨k,hk⟩ := edge_rise (hp.distinct he) ht
  let es := (edgeList p).erase e
  have hr : off es (interp e t) := hp.clear he ht
  have ha : ∀ᶠ w in 𝓝 (interp e t), ∀ f ∈ es, corrected f (interp e t) w = crossing f (interp e t) :=
    es.finite_toSet.eventually_all.mpr (fun f hf => corrected_near (hr f hf))
  have hs : (edgeList p).Perm (e :: es) := List.perm_cons_erase he
  refine ⟨k + (es.map (fun f => crossing f (interp e t))).sum, ?_⟩
  filter_upwards [hk,ha,off_near hr] with w hw₁ hw₂ hw₃
  have hu := (hs.map (fun f => corrected f (interp e t) w)).sum_eq
  rw [corrected_sum,List.map_cons,List.sum_cons,List.map_congr_left hw₂] at hu
  refine ⟨⟨fun h k' => h e he (hw₁.1 k'),fun h f hf hfo => ?_⟩,fun h => ?_,fun h => ?_⟩
  · rcases List.mem_cons.mp (hs.mem_iff.mp hf) with rfl|hf'
    · exact h (on_zero hfo)
    · exact hw₃ f hf' hfo
  · rw [hu,hw₁.2.1 h]
    ring
  · rw [hu,hw₁.2.2 h]

/-- Every neighborhood of a point on a nondegenerate edge contains
points strictly on both sides of its supporting line. -/
theorem both_sides {s : Set plane} (he : e.1 ≠ e.2) (hz : onEdge e z) (hs : s ∈ 𝓝 z) :
    (∃ w ∈ s, 0 < side e w) ∧ (∃ w ∈ s, side e w < 0) := by
  let v : plane := (val e.1.2 - val e.2.2, val e.2.1 - val e.1.1)
  let f : ℝ → plane := fun u => (z.1+u*v.1,z.2+u*v.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hz' : Tendsto f (𝓝 0) (𝓝 z) := by
    have H := hc.continuousAt (x := 0)
    simpa [ContinuousAt,f] using H
  have hr : 0 < v.1^2 + v.2^2 := by
    by_cases h : v.1 = 0
    · have h' : v.2 ≠ 0 := fun h' => he (point_inj (Prod.ext
        (sub_eq_zero.mp h').symm (sub_eq_zero.mp h)))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  have hf (u : ℝ) : side e (f u) = u*(v.1^2 + v.2^2) := by
    have H := on_zero hz
    unfold side at H
    simp only [side,f,v]
    linear_combination H
  have hrpos : ∀ᶠ u in 𝓝[>] (0:ℝ), f u ∈ s :=
    (hz'.mono_left nhdsWithin_le_nhds).eventually hs
  have hrneg : ∀ᶠ u in 𝓝[<] (0:ℝ), f u ∈ s :=
    (hz'.mono_left nhdsWithin_le_nhds).eventually hs
  obtain ⟨a,ha,ha'⟩ := (hrpos.and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := (hrneg.and self_mem_nhdsWithin).exists
  exact ⟨⟨f a,ha,by rw [hf]; exact mul_pos ha' hr⟩,
    ⟨f b,hb,by rw [hf]; exact mul_neg_of_neg_of_pos hb' hr⟩⟩

end Prism.Poly
