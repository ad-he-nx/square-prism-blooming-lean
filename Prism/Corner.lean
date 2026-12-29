module

public import Prism.EdgeBank

/-!
Two consecutive edges have a common strict left side arbitrarily
near their common endpoint, even in the collinear case. For a common
point chosen close enough, straight segments from the two edges to
that point meet no other boundary. These statements use simplicity,
not a blanket convexity assumption on the plate.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {e f : Segment} {t r : ℝ} {a b s : Set plane} {x y : plane}

def blend (x y : plane) (t : ℝ) : plane :=
  ((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2)

theorem blend_cont (x y : plane) : Continuous (blend x y) := by
  unfold blend
  fun_prop

@[simp] theorem blend_zero (x y : plane) : blend x y 0 = x := by simp [blend]
@[simp] theorem blend_one (x y : plane) : blend x y 1 = y := by simp [blend]

theorem blend_side (e : Segment) (x y : plane) (t : ℝ) :
    side e (blend x y t) = (1-t)*side e x + t*side e y := by
  simp only [side,blend]
  ring

theorem blend_mem (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Icc (0:ℝ) 1) :
    blend x y t ∈ s :=
  hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem interp_close {g : ℝ → plane} (hg : Continuous g) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : IsOpen s) (hz : g t ∈ s) : ∃ t ∈ Ioo (0:ℝ) 1, g t ∈ s := by
  rw [←closure_Ioo zero_ne_one] at ht
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp ht _ (hs.preimage hg) hz
  exact ⟨u,hu',hu⟩

theorem left_end (e : Segment) : onEdge e (point e.1) :=
  ⟨0,le_rfl,zero_le_one,(blend_zero (point e.1) (point e.2)).symm⟩

theorem right_end (e : Segment) : onEdge e (point e.2) :=
  ⟨1,zero_le_one,le_rfl,(blend_one (point e.1) (point e.2)).symm⟩

theorem ends_side (hj : e.2 = f.1) : side e (point f.2) = side f (point e.1) := by
  simp only [side,point,hj]
  ring

/-- Two segments on the same line cannot double back without meeting
again. The parameter below gives an explicit second meeting. -/
private theorem straight (hp : ProperFace p) (he : e ∈ edgeList p)
    (hf : f ∈ edgeList p) (hj : e.2 = f.1) (hd : side e (point f.2) = 0)
    (h : 0 < side e x) : 0 < side f x := by
  have hne : e ≠ f := by
    intro heq
    subst f
    exact hp.distinct he hj.symm
  by_contra! h'
  let u := side e x / (side e x - side f x)
  have hpos := sub_pos.mpr (h'.trans_lt h)
  have hu : 0 < u := div_pos h hpos
  have hu' : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hm : interp e u = interp f u := by
    apply Prod.ext
    · simp only [interp,u]
      field_simp
      simp only [side,point,hj] at hd ⊢
      linear_combination -(x.1 - val f.1.1) * hd
    · simp only [interp,u]
      field_simp
      simp only [side,point,hj] at hd ⊢
      linear_combination -(x.2 - val f.1.2) * hd
  rcases hu'.eq_or_lt with h₁|h₁
  · rw [h₁] at hm
    have hg : point e.2 = point f.2 := by simpa [interp,point] using hm
    exact hp.distinct hf (hj.symm.trans (point_inj hg))
  have hmem : onEdge f (interp e u) := hm.symm ▸ interp_onEdge f ⟨hu,h₁⟩
  have hs := hp.regular _ he _ hf _ (interp_onEdge _ ⟨hu,h₁⟩) hmem
  have hne' := interp_internal (hp.distinct he) ⟨hu,h₁⟩
  rcases hs with h''|⟨_,h''⟩|⟨h'',h'''⟩
  · exact hne h''
  · exact hne'.2 h''
  · exact hne'.1 (h'''.trans (congrArg point h''))

theorem common_left (hp : ProperFace p) (he : e ∈ edgeList p)
    (hf : f ∈ edgeList p) (hj : e.2 = f.1)
    (hs : IsOpen s) (hv : point e.2 ∈ s) :
    ∃ q ∈ s, 0 < side e q ∧ 0 < side f q := by
  by_cases hd : side e (point f.2) = 0
  · obtain ⟨q,hq,hq'⟩ := (both_sides (hp.distinct he) (right_end _) (hs.mem_nhds hv)).1
    exact ⟨q,hq,hq',straight hp he hf hj hd hq'⟩
  let m := blend (point e.1) (point f.2) (1/2)
  let q := blend (point e.2) m (side e (point f.2))
  have hs₁ := on_zero (left_end e)
  have hs₂ := on_zero (right_end e)
  have hs₃ : side f (point e.2) = 0 := by rw [hj]; exact on_zero (left_end f)
  have hs₄ := on_zero (right_end f)
  have h₁ : 0 < side e q := by
    unfold q m
    rw [blend_side,blend_side,hs₁,hs₂]
    linarith only [sq_pos_of_ne_zero hd]
  have h₂ : 0 < side f q := by
    unfold q m
    rw [blend_side,blend_side,hs₃,hs₄,←ends_side hj]
    linarith only [sq_pos_of_ne_zero hd]
  obtain ⟨u,hu,hu'⟩ := interp_close (blend_cont (point e.2) q) (left_mem_Icc.mpr zero_le_one)
    hs (by simpa using hv)
  refine ⟨_,hu',?_,?_⟩
  · rw [blend_side,hs₂,mul_zero,zero_add]
    exact mul_pos hu.1 h₁
  · rw [blend_side,hs₃,mul_zero,zero_add]
    exact mul_pos hu.1 h₂

theorem corner_ball (hp : ProperFace p) (he : e ∈ edgeList p)
    (hf : f ∈ edgeList p) (hj : e.2 = f.1) :
    ∃ r > 0, ∀ w ∈ Metric.ball (point e.2) r,
      ∀ g ∈ edgeList p, onEdge g w → g = e ∨ g = f := by
  have hh : ∀ᶠ w in 𝓝 (point e.2), ∀ g ∈ edgeList p, onEdge g w → g = e ∨ g = f := by
    refine (edgeList p).finite_toSet.eventually_all.mpr ?_
    intro g hg
    by_cases h : onEdge g (point e.2)
    · apply Eventually.of_forall
      intro _ _
      rcases hp.regular _ he _ hg _ (right_end _) h with h'|⟨h',_⟩|⟨h',h''⟩
      · exact Or.inl h'.symm
      · have hn : ((edgeList p).map Prod.fst).Nodup := by rw [firsts]; exact hp.nodup
        exact Or.inr (List.inj_on_of_nodup_map hn hg hf (h'.symm.trans hj))
      · exact (hp.distinct he (h'.symm.trans (point_inj h'').symm)).elim
    · filter_upwards [(edge_closed g).isOpen_compl.mem_nhds h] with w hw
      exact fun hw' => (hw hw').elim
  exact Metric.mem_nhds_iff.mp hh

theorem blend_left {q : plane} (hx : 0 ≤ side e x) (hq : 0 < side e q)
    (ht : t ∈ Ioc (0:ℝ) 1) : 0 < side e (blend x q t) := by
  rw [blend_side]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_pos ht.1 hq)

theorem Separation.spoke {q : plane} (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (ha : Touches a e) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : Convex ℝ s) (hx : interp e t ∈ s)
    (hy : q ∈ s) (h₁ : 0 < side e q) (h₂ : 0 < side f q)
    (hh : ∀ w ∈ s, ∀ g ∈ edgeList p, onEdge g w → g = e ∨ g = f)
    (hd : 0 ≤ side f (interp e t) ∨ ∀ w, onEdge f w → side e w ≤ 0) : q ∈ a := by
  let x := interp e t
  let spoke := blend x q '' Ioc (0:ℝ) 1
  have hc : IsPreconnected spoke := isPreconnected_Ioc.image _ (blend_cont _ _).continuousOn
  have hm : x ∈ closure spoke := by
    have H : Ioo (0:ℝ) 1 ⊆ blend x q ⁻¹' closure spoke := fun u hu =>
      subset_closure (show blend x q u ∈ spoke from ⟨u,Ioo_subset_Ioc_self hu,rfl⟩)
    have H' := closure_minimal H (isClosed_closure.preimage (blend_cont x q))
    rw [closure_Ioo zero_ne_one] at H'
    simpa using (show blend x q 0 ∈ closure spoke from H' (left_mem_Icc.mpr zero_le_one))
  have hl : ∀ w ∈ spoke, 0 < side e w := by
    rintro _ ⟨u,hu,rfl⟩
    exact blend_left (on_zero (interp_onEdge _ ht)).ge h₁ hu
  have hoff : ∀ w ∈ spoke, off (edgeList p) w := by
    intro w hw g hg hgw
    have hew := hl w hw
    obtain ⟨u,hu,rfl⟩ := hw
    have h' := blend_mem hs hx hy ⟨hu.1.le,hu.2⟩
    rcases hh _ h' g hg hgw with rfl|rfl
    · exact hew.ne' (on_zero hgw)
    rcases hd with hd|hd
    · exact (blend_left hd h₂ hu).ne' (on_zero hgw)
    exact hew.not_ge (hd _ hgw)
  exact h.approach hp he ha ht hm hc hl hoff ⟨1,right_mem_Ioc.mpr zero_lt_one,blend_one x q⟩

private theorem spoke_ok (hj : e.2 = f.1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (0 ≤ side f (interp e t) ∨ ∀ w, onEdge f w → side e w ≤ 0) ∧
    (0 ≤ side e (interp f t) ∨ ∀ w, onEdge e w → side f w ≤ 0) := by
  have hc : side e (point f.1) = 0 := by rw [← hj]; exact on_zero (right_end e)
  have hd : side f (point e.2) = 0 := by rw [hj]; exact on_zero (left_end f)
  have hf (u : ℝ) : side f (interp e u) = (1-u)*side e (point f.2) := by
    change side f (blend (point e.1) (point e.2) u) = _
    rw [blend_side,hd,←ends_side hj,mul_zero,add_zero]
  have he (u : ℝ) : side e (interp f u) = u*side e (point f.2) := by
    change side e (blend (point f.1) (point f.2) u) = _
    rw [blend_side,hc,mul_zero,zero_add]
  rcases le_total 0 (side e (point f.2)) with h|h
  · rw [hf,he]
    exact ⟨Or.inl (mul_nonneg (sub_nonneg.mpr ht.2.le) h),Or.inl (mul_nonneg ht.1.le h)⟩
  refine ⟨Or.inr ?_,Or.inr ?_⟩
  · rintro _ ⟨u,hu,_,rfl⟩
    exact (he u).trans_le (mul_nonpos_of_nonneg_of_nonpos hu h)
  · rintro _ ⟨u,_,hu,rfl⟩
    exact (hf u).trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h)

theorem Separation.corner (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (hf : f ∈ edgeList p) (hj : e.2 = f.1)
    (ha : Touches a e) (hb : Touches b f) : False := by
  obtain ⟨r,hr,hr'⟩ := corner_ball hp.toProperFace he hf hj
  let s := Metric.ball (point e.2) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hs' : Convex ℝ s := convex_ball _ _
  have hx : point e.2 ∈ s := Metric.mem_ball_self hr
  obtain ⟨q,hq,h₁,h₂⟩ := common_left hp.toProperFace he hf hj hs hx
  obtain ⟨t,ht,ht'⟩ := interp_close (interp_cont e) (right_mem_Icc.mpr zero_le_one) hs
    (by simpa [interp,point] using hx)
  obtain ⟨u,hu,hu'⟩ := interp_close (interp_cont f) (left_mem_Icc.mpr zero_le_one) hs
    (by simpa [interp,point,hj] using hx)
  have ha' := h.spoke hp he ha ht hs' ht' hq h₁ h₂ hr' (spoke_ok hj ht).1
  have hb' := h.flip.spoke hp hf hb hu hs' hu' hq h₂ h₁
    (fun w hw g hg hgw => (hr' w hw g hg hgw).symm) (spoke_ok hj hu).2
  exact disjoint_left.mp h.disjoint ha' hb'

theorem Separation.transmit (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (hf : f ∈ edgeList p) (hj : e.2 = f.1) :
    Touches a e ↔ Touches a f := by
  constructor
  · intro ha
    exact (h.belongs hp hf).resolve_right (h.corner hp he hf hj ha)
  · intro ha
    exact (h.belongs hp he).resolve_right (fun hb => h.flip.corner hp he hf hj hb ha)

end Prism.Poly
