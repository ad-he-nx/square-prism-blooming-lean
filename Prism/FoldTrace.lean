module

public import Prism.FoldCuts

/-! The open material covers exactly the complement of the cut
in the closed boundary, counted once. -/
@[expose] public noncomputable section
namespace Prism
open Poly Set

namespace Folded

private theorem slot_avoids {h : ℝ} (hh : 0 < h) {w : Slot} (hw : w.openAt h) :
    w.loc h ∉ cutTrace h := by
  cases w with
  | lower j z =>
    rintro (⟨_,i,hi⟩|⟨he,_⟩|⟨_,hv⟩)
    · exact material_awayLower hw i hi
    · exact hh.ne he
    · exact square_free hw.1 hv
  | upper i z =>
    rintro (⟨he,_⟩|⟨_,ha⟩|⟨_,hv⟩)
    · exact hh.ne' he
    · rcases ha with hs|⟨b,hb⟩
      · exact (material_awayUpper hw).1 hs
      · exact (material_awayUpper hw).2 b hb
    · exact square_free hw.1 hv
  | strip i a x d =>
    rintro (⟨_,j,hj⟩|⟨_,ha⟩|⟨_,hv⟩)
    · exact marked_lower hw.1 j hj
    · rcases ha with hs|⟨b,hb⟩
      · exact (marked_upper hw.1).1 hs
      · exact (marked_upper hw.1).2 b hb
    · exact mark_free hw.1 hv

private theorem realize {h : ℝ} (w : Slot) (hw : w.openAt h) :
    w.loc h ∈ place (origin h) '' Prism.inside squareTiles h :=
  ⟨w.label h,(Slot.open_iff h w).mpr hw,Slot.at_origin h w⟩

private theorem open_strip {h d x : ℝ} (i : Side) (hx : x ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc 0 h)
    (hn : level (G i x 0) d ∉ cutTrace h) :
    level (G i x 0) d ∈ place (origin h) '' Prism.inside squareTiles h := by
  obtain ⟨a,ha⟩ := free_mark (i := i) hx (fun hv => hn (Or.inr (Or.inr ⟨hd,hv⟩)))
  exact realize (.strip i a x d) ⟨ha,hd⟩

private theorem open_face {h d : ℝ} (hh : 0 < h) {z : plane} (hz : gridBox z)
    (hd : d = 0 ∨ d = h) (hn : level z d ∉ cutTrace h) :
    level z d ∈ place (origin h) '' Prism.inside squareTiles h := by
  by_cases hs : square z
  · rcases hd with e|e
    · subst d
      have ha : awayLower z := fun i hi => hn (Or.inl ⟨rfl,i,hi⟩)
      obtain ⟨j,hj,_⟩ := lower_partition hs ha
      exact realize (.lower j z) hj
    · subst d
      have ha : awayUpper z := ⟨fun he => hn (Or.inr (Or.inl ⟨rfl,Or.inl he⟩)),
        fun b hb => hn (Or.inr (Or.inl ⟨rfl,Or.inr ⟨b,hb⟩⟩))⟩
      obtain ⟨i,hi,_⟩ := upper_partition hs ha
      exact realize (.upper i z) hi
  obtain ⟨i,x,hx,rfl⟩ := rim_of_closed hz hs
  have hd' : d ∈ Icc 0 h := by rcases hd with e|e <;> subst d <;> exact ⟨by linarith,by linarith⟩
  exact open_strip i hx hd' hn

end Folded
open Folded

theorem interior_labels {h : ℝ} : Prism.inside squareTiles h ⊆ sheet h := by
  intro x hx
  obtain ⟨w,rfl⟩ := Slot.encode h x
  exact (Slot.closed_iff h w).mpr (Slot.extend ((Slot.open_iff h w).mp hx))

theorem open_cover {h : ℝ} (hh : 0 < h) :
    place (origin h) '' Prism.inside squareTiles h = frontier (Solid.box h) \ cutTrace h := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← covers hh]
      exact ⟨x,interior_labels hx,rfl⟩
    · obtain ⟨w,rfl⟩ := Slot.encode h x
      rw [Slot.at_origin]
      exact slot_avoids hh ((Slot.open_iff h w).mp hx)
  · rw [Solid.boundary_eq hh]
    rintro ⟨x,y,z⟩ ⟨(h0|h1)|hs,hn⟩
    · obtain ⟨hg,he⟩ := face_eq.mp h0
      exact open_face hh hg (Or.inl he) hn
    · obtain ⟨hg,he⟩ := face_eq.mp h1
      exact open_face hh hg (Or.inr he) hn
    · obtain ⟨i,t,ht,d,hd,he⟩ := mem_iUnion.mp hs
      rw [he] at hn ⊢
      exact open_strip i ht hd hn

theorem folded_bijection {h : ℝ} (hh : 0 < h) :
    Set.BijOn (place (origin h)) (Prism.inside squareTiles h) (frontier (Solid.box h) \ cutTrace h) := by
  rw [← open_cover hh]
  exact ⟨mapsTo_image _ _,starts hh,Subset.rfl⟩

theorem omitted_eq_cut {h : ℝ} (hh : 0 < h) :
    frontier (Solid.box h) \ (place (origin h) '' Prism.inside squareTiles h) = cutTrace h := by
  rw [open_cover hh]
  ext p
  constructor
  · intro hm
    by_contra hn
    exact hm.2 ⟨hm.1,hn⟩
  · intro hp
    exact ⟨cut_on_boundary hh hp,fun h => h.2 hp⟩

end Prism
