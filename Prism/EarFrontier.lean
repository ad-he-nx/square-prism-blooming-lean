module

public import Prism.Ear

/-! Boundary of a triangle and the winding number on its exterior. -/
@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

def edgeSet (es : List Segment) := {w : plane | ∃ e ∈ es, onEdge e w}

theorem edgeSet_cons (e : Segment) (es : List Segment) (z : plane) :
    z ∈ edgeSet (e::es) ↔ onEdge e z ∨ z ∈ edgeSet es := by
  simp [edgeSet]

theorem edgeSet_perm {es fs : List Segment} (h : es.Perm fs) : edgeSet es = edgeSet fs := by
  ext x
  simp only [edgeSet,mem_ofPred_eq,h.mem_iff]

theorem side_swap (e : Segment) (z : plane) : side e.swap z = -side e z := by
  simp only [side,Prod.fst_swap,Prod.snd_swap]
  ring

namespace Ear
variable {t : Ear} {e : Segment} {u v w : ℝ} {z : plane}

theorem edges (t : Ear) (z : plane) :
    z ∈ edgeSet (edgeList t.polygon) ↔
      onEdge t.first z ∨ onEdge t.last z ∨ onEdge t.base z := by
  rw [edge_list]
  simp [edgeSet,on_swap]

theorem first_ne (ht : t.positive = true) : t.a ≠ t.b := by
  intro h
  have hh := area_pos ht
  simp [area,side,first,h] at hh

theorem last_ne (ht : t.positive = true) : t.b ≠ t.c := by
  intro h
  have hh := area_pos ht
  simp [area,side,first,point,h] at hh

theorem base_ne (ht : t.positive = true) : t.a ≠ t.c := by
  intro h
  have hh := area_pos ht
  simp [area,side,first,point,h] at hh

theorem edge_distinct (ht : t.positive = true) (he : e ∈ edgeList t.polygon) :
    e.1 ≠ e.2 := by
  rw [edge_list] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact first_ne ht
  · exact last_ne ht
  · exact (base_ne ht).symm

theorem vertex_in (t : Ear) : point t.a ∈ t.hull ∧ point t.b ∈ t.hull ∧ point t.c ∈ t.hull :=
  ⟨subset_convexHull ℝ _ (mem_range_self (f := t.vertices) 0),
    subset_convexHull ℝ _ (mem_range_self (f := t.vertices) 1),
    subset_convexHull ℝ _ (mem_range_self (f := t.vertices) 2)⟩

theorem edge_in (he : e ∈ edgeList t.polygon) (hz : onEdge e z) : z ∈ t.hull := by
  have hh : point e.1 ∈ t.hull ∧ point e.2 ∈ t.hull := by
    obtain ⟨ha,hb,hc⟩ := t.vertex_in
    rw [edge_list] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨ha,hb⟩
    · exact ⟨hb,hc⟩
    · exact ⟨hc,ha⟩
  obtain ⟨u,hu,hu',rfl⟩ := hz
  exact blend_mem t.hull_convex hh.1 hh.2 ⟨hu,hu'⟩

theorem edge_side (ht : t.positive = true) (he : e ∈ edgeList t.polygon)
    (hz : z ∈ t.hull) : 0 ≤ side e z := by
  obtain ⟨ha,hb,hc⟩ := nonneg_sides ht hz
  rw [edge_list] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

theorem base_mix (t : Ear) (hu : 0 ≤ u) (hw : 0 ≤ w) (h : u+0+w=1) :
    onEdge t.base (t.mix u 0 w) :=
  ⟨w,hw,by linarith,by simp [mix,base,show u=1-w by linarith]⟩

theorem edge_boundary (ht : t.positive = true) :
    frontier t.hull = edgeSet (edgeList t.polygon) := by
  rw [t.hull_compact.isClosed.frontier_eq]
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    obtain ⟨u,v,w,hu,hv,hw,h,rfl⟩ := hull_bary hz
    rw [edges]
    rcases hu.eq_or_lt with h'|hu
    · subst u
      right; left
      exact ⟨w,hw,by linarith, by simp [mix,last,show v=1-w by linarith]⟩
    rcases hv.eq_or_lt with h'|hv
    · subst v
      exact Or.inr (Or.inr (t.base_mix hu.le hw h))
    rcases hw.eq_or_lt with h'|hw
    · subst w
      exact Or.inl ⟨v,hv.le,by linarith,by simp [mix,first,show u=1-v by linarith]⟩
    exfalso
    have ha := area_pos ht
    apply hn
    apply interior_of_sides ht
    · rw [mix_first _ h]
      exact mul_pos hw ha
    · rw [mix_last _ h]
      exact mul_pos hu ha
    · rw [mix_base _ h]
      exact mul_pos hv ha
  · rintro ⟨e,he,hz⟩
    refine ⟨edge_in he hz, fun hi => ?_⟩
    obtain ⟨x,hx,hx'⟩ := (both_sides (edge_distinct ht he) hz (mem_interior_iff_mem_nhds.mp hi)).2
    exact hx'.not_ge (edge_side ht he hx)

theorem disk (ht : t.positive = true) : IsDisk t.hull (edgeSet (edgeList t.polygon)) := by
  rw [← edge_boundary ht]
  exact IsDisk.convex t.hull_convex t.hull_compact (interior_nonempty ht)

theorem outside_edge (ht : t.positive = true) (h : z ∉ t.hull) :
    ∃ e ∈ edgeList t.polygon, side e z < 0 := by
  by_contra! h'
  rw [edge_list] at h'
  exact h (hull_of_sides ht (h' _ (by simp)) (h' _ (by simp)) (h' _ (by simp)))

private theorem negative_ray (t : Ear) (h : side e z < 0) :
    ∃ y, side e y < 0 ∧ winding t.polygon y = 0 := by
  have H (r : ℝ) : side e (r,z.2) = side e z - (r-z.1)*(val e.2.2 - val e.1.2) := by
    simp only [side]
    ring
  have hw (x : plane) : winding t.polygon x =
      crossing t.first x + (crossing t.last x + crossing t.base.swap x) := by
    simp [winding,edge_list]
  rcases le_total 0 (val e.2.2 - val e.1.2) with hd|hd
  · let r := max (max z.1 (val t.a.1)) (max (val t.b.1) (val t.c.1)) + 1
    have hr : max (max z.1 (val t.a.1)) (max (val t.b.1) (val t.c.1)) < r :=
      lt_add_of_pos_right _ zero_lt_one
    simp only [max_lt_iff] at hr
    refine ⟨(r,z.2), ?_, ?_⟩
    · rw [H]
      exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr.1.1.le) hd)) h
    · rw [hw,(side_of_box t.first (r,z.2)).1 hr.1.2 hr.2.1,(side_of_box t.last (r,z.2)).1 hr.2.1 hr.2.2,
        (side_of_box t.base.swap (r,z.2)).1 hr.2.2 hr.1.2,zero_add,zero_add]
  · let r := min (min z.1 (val t.a.1)) (min (val t.b.1) (val t.c.1)) - 1
    have hr : r < min (min z.1 (val t.a.1)) (min (val t.b.1) (val t.c.1)) :=
      sub_lt_self _ zero_lt_one
    simp only [lt_min_iff] at hr
    refine ⟨(r,z.2), ?_, ?_⟩
    · rw [H]
      exact lt_of_le_of_lt (sub_le_self _
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr.1.1.le) hd)) h
    · rw [hw,(side_of_box t.first (r,z.2)).2 hr.1.2 hr.2.1,(side_of_box t.last (r,z.2)).2 hr.2.1 hr.2.2,
        (side_of_box t.base.swap (r,z.2)).2 hr.2.2 hr.1.2]
      simp only [first,last,base,Prod.fst_swap,Prod.snd_swap]
      ring

theorem winding_vanishes (ht : t.positive = true) (h : z ∉ t.hull) :
    winding t.polygon z = 0 := by
  obtain ⟨f,hf,hf'⟩ := outside_edge ht h
  obtain ⟨y,hy,hy'⟩ := t.negative_ray hf'
  have hc : IsPreconnected {x | side f x < 0} := by
    have H := (convex_left f.swap).isPreconnected
    simpa [side_swap] using H
  refine Eq.trans ?_ hy'
  refine hc.induction₂ (fun x y => winding t.polygon x = winding t.polygon y) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ hh => hh.symm) hf' hy
  intro x hx
  have hh : off (edgeList t.polygon) x := fun _ hg h' =>
    (show side f x < 0 from hx).not_ge (edge_side ht hf (edge_in hg h'))
  filter_upwards [(winding_near hh).filter_mono nhdsWithin_le_nhds] with z hz
  exact hz.symm

end Ear
end Prism.Poly
