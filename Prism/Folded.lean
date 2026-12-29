module

public import Prism.FoldCover
public import Prism.FoldRim
public import Prism.Bank

/-! Any coincidence of a sheet label with an interior material point
in the folded state is an exact identification forced by the hinges. -/
@[expose] public noncomputable section
namespace Prism
open Poly Folded

private theorem Folded.Slot.forced
    {h : ℝ} (hh : 0 < h)
    {u v : Slot} (hu : u.openAt h) (hv : v.closedAt h) (he : u.loc h = v.loc h) :
    Glued h (u.label h) (v.label h) := by
  cases u <;> cases v <;> simp only [Slot.loc,level_eq] at he
  · obtain ⟨rfl,_⟩ := he
    rcases hv with hi|⟨e,he',ho⟩
    · rw [avoid_lower_overlap hu hi]; exact .refl _
    · exact (lower_off hu.1 (material_awayLower hu) _ e he' ho).elim
  · exact (hh.ne he.2).elim
  · obtain ⟨rfl,_⟩ := he
    exact (rim_not_open _ _ hu.1).elim
  · exact (hh.ne' he.2).elim
  · obtain ⟨rfl,_⟩ := he
    rcases hv with hi|⟨e,he',ho⟩
    · rw [avoid_upper_overlap hu hi]; exact .refl _
    · exact (upper_off hu.1 (material_awayUpper hu) _ e he' ho).elim
  · obtain ⟨rfl,_⟩ := he
    exact (rim_not_open _ _ hu.1).elim
  · obtain ⟨e,rfl⟩ := he
    rw [← e] at hv ⊢
    rw [lower_at_mark hu.1 hv]
    exact hinge_lower hu.1
  · obtain ⟨e,rfl⟩ := he
    rw [← e] at hv ⊢
    rw [upper_at_mark hu.1 hv]
    exact hinge_upper hu.1
  · obtain ⟨rfl,rfl,rfl⟩ := same_strip hu.1 hv.1 he.1
    rw [he.2]; exact .refl _

theorem folded_glued
    {h : ℝ} (hh : 0 < h) {x y : Label}
    (hx : x ∈ Prism.inside squareTiles h) (hy : y ∈ sheet h)
    (he : place (origin h) x = place (origin h) y) :
    Glued h x y := by
  obtain ⟨u,rfl⟩ := Slot.encode h x
  obtain ⟨v,rfl⟩ := Slot.encode h y
  rw [Slot.at_origin,Slot.at_origin] at he
  exact Slot.forced hh ((Slot.open_iff h u).mp hx) ((Slot.closed_iff h v).mp hy) he

theorem folded_identification {h : ℝ} (hh : 0 < h) {x y : Label}
    (hx : x ∈ Prism.inside squareTiles h) (hy : y ∈ sheet h)
    (he : place (origin h) x = place (origin h) y) {s : Scene} (hs : rigid h s) :
    place s x = place s y := (folded_glued hh hx hy he).eval hs

end Prism
