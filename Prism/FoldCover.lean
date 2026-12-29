module

public import Prism.FoldChart
public import Prism.EdgeBox

/-! Exact coverage of the closed prism boundary and injectivity on
the material interiors in the initially folded position. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

namespace Folded

private theorem lower_closed {z : plane} (hz : square z) :
    ∃ j : Option Side, panel (lowerPiece j) z := by
  by_cases ha : awayLower z
  · obtain ⟨j,hj,_⟩ := lower_partition hz ha
    exact ⟨j,Or.inl hj⟩
  unfold awayLower at ha
  push Not at ha
  obtain ⟨i,e,he,ho⟩ := ha
  refine ⟨some i,Or.inr ⟨e,?_,ho⟩⟩
  rw [lowerPiece,lower_edges]
  split <;> simp only [List.mem_append,he,or_true,true_or]

private theorem upper_closed {z : plane} (hz : square z) :
    ∃ i : Side, panel (U i) z := by
  by_cases ha : awayUpper z
  · obtain ⟨i,hi,_⟩ := upper_partition hz ha
    exact ⟨i,Or.inl hi⟩
  by_cases hw : z ∈ support spine
  · obtain ⟨e,he,ho⟩ := hw
    refine ⟨(false,true),Or.inr ⟨e,?_,ho⟩⟩
    rw [upper_odd_edges]
    simp only [Bool.false_eq_true,ite_false,List.mem_append,he,true_or]
  have hb : ¬ ∀ b, z ∉ support (upperArc b) := fun h => ha ⟨hw,h⟩
  push Not at hb
  obtain ⟨b,e,he,ho⟩ := hb
  refine ⟨(b,false),Or.inr ⟨e,?_,ho⟩⟩
  rw [upper_even_edges]
  simp only [List.mem_append,he,or_true,true_or]

theorem rim_of_closed {z : plane} (hz : gridBox z) (hn : ¬ square z) :
    ∃ i : Side, ∃ x ∈ Icc (0:ℝ) 1, z = G i x 0 := by
  rcases z with ⟨x,y⟩
  change 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 at hz
  obtain ⟨xl,xh,yl,yh⟩ := hz
  rcases xl.eq_or_lt with e|a
  · exact ⟨(false,false),y,⟨yl,yh⟩,by simp [G,← e]⟩
  rcases xh.eq_or_lt with e|b
  · exact ⟨(true,false),1-y,⟨sub_nonneg.mpr yh,sub_le_self _ yl⟩,by simp [G,e]⟩
  rcases yl.eq_or_lt with e|c
  · exact ⟨(false,true),x,⟨xl,xh⟩,by simp [G,← e]⟩
  rcases yh.eq_or_lt with e|d
  · exact ⟨(true,true),1-x,⟨sub_nonneg.mpr xh,sub_le_self _ xl⟩,by simp [G,e]⟩
  · exact (hn ⟨a,b,c,d⟩).elim

private theorem put {h : ℝ} (w : Slot) (hw : w.closedAt h) :
    w.loc h ∈ place (origin h) '' sheet h :=
  ⟨w.label h,(Slot.closed_iff h w).mpr hw,Slot.at_origin h w⟩

private theorem put_strip {h d x : ℝ} (i : Side) (hx : x ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc 0 h) :
    level (G i x 0) d ∈ place (origin h) '' sheet h := by
  obtain ⟨a,ha⟩ := strip_covered i hx
  exact put (.strip i a x d) ⟨ha,hd⟩

private theorem put_cap {h d : ℝ} (hh : 0 < h) {z : plane} (hz : gridBox z)
    (hd : d = 0 ∨ d = h) : level z d ∈ place (origin h) '' sheet h := by
  by_cases hs : square z
  · rcases hd with rfl|rfl
    · obtain ⟨j,hj⟩ := lower_closed hs
      exact put (.lower j z) hj
    · obtain ⟨i,hi⟩ := upper_closed hs
      exact put (.upper i z) hi
  obtain ⟨i,x,hx,rfl⟩ := rim_of_closed hz hs
  exact put_strip i hx (by rcases hd with rfl|rfl <;> exact ⟨by linarith,by linarith⟩)

theorem face_eq {x y z d : ℝ} :
    (x,y,z) ∈ Solid.face d ↔ gridBox (x,y) ∧ z = d := by
  simp only [Solid.face,mem_prod,mem_Icc,mem_singleton_iff,gridBox,and_assoc]

private theorem is_boundary {h : ℝ} (w : Slot) (hw : w.closedAt h) :
    w.loc h ∈ Solid.face 0 ∪ Solid.face h ∪ ⋃ i : Side, Solid.sideRect h i := by
  cases w with
  | lower j z =>
    have proper : ProperFace (lowerPiece j) := by
      cases j with
      | none => exact root_face
      | some i => exact leaf_face i
    exact Or.inl (Or.inl (face_eq.mpr ⟨panel_gridBox proper hw,rfl⟩))
  | upper i z =>
    exact Or.inl (Or.inr (face_eq.mpr ⟨panel_gridBox (upper_face i) hw,rfl⟩))
  | strip i a x d =>
    exact Or.inr (mem_iUnion.mpr ⟨i,x,in_range hw.1,d,hw.2,rfl⟩)

theorem Slot.unique {h : ℝ} (hh : 0 < h) {u v : Slot}
    (hu : u.openAt h) (hv : v.openAt h) (he : u.loc h = v.loc h) : u = v := by
  cases u <;> cases v <;> simp only [Slot.loc,level_eq] at he
  · obtain ⟨rfl,_⟩ := he
    rw [avoid_lower_overlap hu hv]
  · exact (hh.ne he.2).elim
  · obtain ⟨rfl,_⟩ := he
    exact (rim_not_open _ _ hu.1).elim
  · exact (hh.ne' he.2).elim
  · obtain ⟨rfl,_⟩ := he
    rw [avoid_upper_overlap hu hv]
  · obtain ⟨rfl,_⟩ := he
    exact (rim_not_open _ _ hu.1).elim
  · obtain ⟨e,_⟩ := he
    rw [← e] at hv
    exact (rim_not_open _ _ hv.1).elim
  · obtain ⟨e,_⟩ := he
    rw [← e] at hv
    exact (rim_not_open _ _ hv.1).elim
  · obtain ⟨rfl,rfl,rfl⟩ := same_strip hu.1 (mark_incl hv.1) he.1
    rw [he.2]

end Folded
open Folded

theorem covers {h : ℝ} (hh : 0 < h) :
    place (origin h) '' sheet h = frontier (Solid.box h) := by
  rw [Solid.boundary_eq hh]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,rfl⟩ := Slot.encode h x
    rw [Slot.at_origin]
    exact is_boundary w ((Slot.closed_iff h w).mp hx)
  · rintro ⟨x,y,z⟩ ((h0|h1)|hs)
    · obtain ⟨hg,he⟩ := face_eq.mp h0
      exact put_cap hh hg (Or.inl he)
    · obtain ⟨hg,he⟩ := face_eq.mp h1
      exact put_cap hh hg (Or.inr he)
    · obtain ⟨i,t,ht,d,hd,he⟩ := mem_iUnion.mp hs
      rw [he]
      exact put_strip i ht hd

theorem starts {h : ℝ} (hh : 0 < h) : Unobstructed squareTiles h (origin h) := by
  intro x hx y hy he
  obtain ⟨u,rfl⟩ := Slot.encode h x
  obtain ⟨v,rfl⟩ := Slot.encode h y
  rw [Slot.at_origin,Slot.at_origin] at he
  rw [Slot.unique hh ((Slot.open_iff h u).mp hx) ((Slot.open_iff h v).mp hy) he]

end Prism
