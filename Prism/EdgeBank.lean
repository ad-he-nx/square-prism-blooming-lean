module

public import Prism.PanelTopology

/-!
For any decomposition into two disjoint open sets, every relative
edge interior is incident with exactly one of the two sets.
Both sets, if nonempty, meet an edge in this sense.
-/
@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {e : Segment} {t : ℝ} {a b s : Set plane}

structure Separation (p : Polygon) (a b : Set plane) : Prop where
  left : IsOpen a
  right : IsOpen b
  covers : {z | material p z} = a ∪ b
  disjoint : Disjoint a b

def Touches (a : Set plane) (e : Segment) : Prop :=
  ∃ t ∈ Ioo (0:ℝ) 1, interp e t ∈ closure a

theorem Separation.flip (h : Separation p a b) : Separation p b a :=
  ⟨h.right,h.left,h.covers.trans (union_comm _ _),h.disjoint.symm⟩

theorem Separation.subset (h : Separation p a b) : a ⊆ {w | material p w} := by
  rw [h.covers]
  exact subset_union_left

theorem Separation.bank_disjoint (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : interp e t ∈ closure a) (hb : interp e t ∈ closure b) : False := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (bank_side hp he ht)
  let s := Metric.ball (interp e t) r ∩ {w | 0 < side e w}
  have hc : IsPreconnected s := ((convex_ball _ _).inter (convex_left e)).isPreconnected
  have hs : s ⊆ a ∪ b := by
    rw [← h.covers]
    exact fun _ hw => (hr' hw.1).1.mpr hw.2
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp ha _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hb _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have he' : (s ∩ a).Nonempty := ⟨x, ⟨hx,(hr' hx).1.mp (h.subset hx')⟩,hx'⟩
  have hs' := hc.subset_left_of_subset_union h.left h.right h.disjoint hs he'
  have hy'' : y ∈ s := ⟨hy,(hr' hy).1.mp (h.flip.subset hy')⟩
  exact disjoint_left.mp h.disjoint (hs' hy'') hy'

theorem Separation.whole_edge (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (ha : Touches a e) (ht : t ∈ Ioo (0:ℝ) 1) :
    interp e t ∈ closure a := by
  let s := interp e '' Ioo (0:ℝ) 1
  have hc : IsPreconnected s := isPreconnected_Ioo.image _ (interp_cont e).continuousOn
  have hs : s ⊆ closure a ∪ closure b := by
    rw [←closure_union,←h.covers]
    rintro _ ⟨_,hu,rfl⟩
    exact edge_mem_closure hp he (interp_onEdge _ hu)
  have hd : s ∩ (closure a ∩ closure b) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨_,hu,rfl⟩,hu',hv'⟩
    exact h.bank_disjoint hp he hu hu' hv'
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc _ _ isClosed_closure isClosed_closure
      hs hd with h'|h'
  · exact h' ⟨t,ht,rfl⟩
  obtain ⟨u,hu,hu'⟩ := ha
  exact (h.bank_disjoint hp he hu hu' (h' ⟨u,hu,rfl⟩)).elim

theorem Separation.belongs (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) : Touches a e ∨ Touches b e := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hm := edge_mem_closure hp he (interp_onEdge _ ht)
  rw [h.covers,closure_union] at hm
  exact hm.imp (fun ha => ⟨_,ht,ha⟩) (fun hb => ⟨_,ht,hb⟩)

theorem Separation.exclusive (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (ha : Touches a e) (hb : Touches b e) : False := by
  obtain ⟨u,hu,hu'⟩ := hb
  exact h.bank_disjoint hp he hu (h.whole_edge hp he ha hu) hu'

theorem Separation.occurs (h : Separation p a b) (hp : CertifiedFace p) (ha : a.Nonempty) :
    ∃ e ∈ edgeList p, Touches a e := by
  obtain ⟨x,hx⟩ := ha
  have hc : Continuous (fun y : ℝ => (x.1,y)) := by fun_prop
  have hinf : {y : ℝ | (x.1,y) ∈ a}.Infinite :=
    infinite_of_mem_nhds x.2 ((h.left.preimage hc).mem_nhds hx)
  obtain ⟨v,hv,hv'⟩ := hinf.exists_notMem_finite (p.finite_toSet.image (fun u => val u.2))
  let s := (fun u : ℝ => (u,v)) '' (univ : Set ℝ)
  have hc' : IsPreconnected s := isPreconnected_univ.image _
    (show Continuous (fun u : ℝ => (u,v)) by fun_prop).continuousOn
  have hw : ∃ w ∈ s, w ∈ closure a ∧ w ∉ a := by
    by_contra! h'
    have hsub : s ⊆ a ∪ (closure a)ᶜ := by
      intro w hw
      by_cases hw' : w ∈ closure a
      · exact Or.inl (h' w hw hw')
      exact Or.inr hw'
    have hd : Disjoint a (closure a)ᶜ := disjoint_left.mpr (fun _ hw hw' => hw' (subset_closure hw))
    have hsa := hc'.subset_left_of_subset_union h.left isClosed_closure.isOpen_compl hd hsub
      ⟨(x.1,v), ⟨x.1,mem_univ _,rfl⟩,hv⟩
    have hm : material p (0,v) := h.subset (hsa ⟨0,mem_univ _,rfl⟩)
    exact lt_irrefl _ hm.1.1
  obtain ⟨w,⟨u,_,rfl⟩,hw,hw'⟩ := hw
  have hm : ¬material p (u,v) := by
    intro hm
    have hh : (u,v) ∈ a ∪ b := h.covers ▸ hm
    exact disjoint_left.mp (h.disjoint.closure_left h.right) hw (hh.resolve_left hw')
  have hpw := (hp.panel_eq _).mpr (closure_mono h.subset hw)
  obtain ⟨f,hf,t,ht,ht',he⟩ := hpw.resolve_left hm
  have he' := congrArg Prod.snd he
  simp only [] at he'
  have ht₀ : 0 < t := by
    rcases ht.eq_or_lt with h'|h'
    · apply (hv' ⟨f.1,(ends_mem hf).1,?_⟩).elim
      simpa [←h'] using he'.symm
    exact h'
  have ht₁ : t < 1 := by
    rcases ht'.eq_or_lt with h'|h'
    · apply (hv' ⟨f.2,(ends_mem hf).2,?_⟩).elim
      simpa [h'] using he'.symm
    exact h'
  have hpt : (u,v) = interp f t := he
  exact ⟨f,hf,t,⟨ht₀,ht₁⟩,by rw [← hpt]; exact hw⟩

/-- A connected approach on the left side of an edge lies in its
incident open set. -/
theorem Separation.approach (h : Separation p a b) (hp : CertifiedFace p)
    (he : e ∈ edgeList p) (ha : Touches a e)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : interp e t ∈ closure s) (hc : IsPreconnected s)
    (hl : ∀ w ∈ s, 0 < side e w) (hoff : ∀ w ∈ s, off (edgeList p) w) : s ⊆ a := by
  have hm : (s ∩ {w | material p w}).Nonempty := by
    obtain ⟨w,hw,hw'⟩ := frequently_iff.mp (mem_closure_iff_frequently.mp hs) (bank_side hp he ht)
    exact ⟨w,hw',hw.1.mpr (hl w hw')⟩
  have hsub := connected_inside hp hc hoff hm
  rw [h.covers] at hsub
  by_cases hsa : (s ∩ a).Nonempty
  · exact hc.subset_left_of_subset_union h.left h.right h.disjoint hsub hsa
  have hsb : s ⊆ b := by
    intro w hw
    exact (hsub hw).resolve_left (fun hw' => hsa ⟨w,hw,hw'⟩)
  exact (h.bank_disjoint hp he ht (h.whole_edge hp he ha ht) (closure_mono hsb hs)).elim

end Prism.Poly
