module

public import Prism.Cuts

/-! Positive margins between the four closed lower leaves. -/
@[expose] public noncomputable section
namespace Prism
open Poly

private def toward (b : Bool) (x : ℝ) : ℝ := if b then 1-x else x

private def fits (i : Side) (z : plane) : Prop :=
  let X := toward i.1 z.1
  let Y := toward i.1 z.2
  if i.2 then 0.0018 ≤ X ∧ Y ≤ 0.026
  else X ≤ 0.031 ∧ Y ≤ 0.711 ∧ (X ≤ 0.001 ∨ 0.038 ≤ Y)

private theorem fits_closed (i : Side) : IsClosed {z : plane | fits i z} := by
  have hf : Continuous (fun z : plane => toward i.1 z.1) := by
    unfold toward; split <;> fun_prop
  have hg : Continuous (fun z : plane => toward i.1 z.2) := by
    unfold toward; split <;> fun_prop
  simp only [fits]
  split
  · exact (isClosed_le continuous_const hf).inter (isClosed_le hg continuous_const)
  · exact (isClosed_le hf continuous_const).inter
      ((isClosed_le hg continuous_const).inter
        ((isClosed_le hf continuous_const).union (isClosed_le continuous_const hg)))

private theorem exclude {i : Side} {z : plane} (h : squareTiles.L i z) (r : Rect)
    (hc : r.outside (L i) = true) : ¬r.holds z := fun hz => Rect.excludes hc hz h.2

private theorem fits_leaf {i : Side} {z : plane} (h : squareTiles.L i z) : fits i z := by
  rcases lower_in h with ⟨hx,hx',hy,hy'⟩
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [fits, toward, Bool.false_eq_true, ite_false, ite_true]
  · refine ⟨le_of_not_gt (fun he => ?_),le_of_not_gt (fun he => ?_),?_⟩
    · apply exclude h ⟨31000000000000000, scale, 0, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨by linarith,hx',hy,hy'⟩
    · apply exclude h ⟨0, scale, 711000000000000000, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,hx',by linarith,hy'⟩
    · by_contra! hbad
      apply exclude h ⟨1000000000000000, scale, 0, 38000000000000000⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨by linarith,hx',hy,by linarith⟩
  · refine ⟨le_of_not_gt (fun he => ?_),le_of_not_gt (fun he => ?_)⟩
    · apply exclude h ⟨0, 1800000000000000, 0, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,by linarith,hy,hy'⟩
    · apply exclude h ⟨0, scale, 26000000000000000, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,hx',by linarith,hy'⟩
  · refine ⟨le_of_not_gt (fun he => ?_),le_of_not_gt (fun he => ?_),?_⟩
    · apply exclude h ⟨0, 969000000000000000, 0, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,by linarith,hy,hy'⟩
    · apply exclude h ⟨0, scale, 0, 289000000000000000⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,hx',hy,by linarith⟩
    · by_contra! hbad
      apply exclude h ⟨0, 999000000000000000, 962000000000000000, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,by linarith,by linarith,hy'⟩
  · refine ⟨le_of_not_gt (fun he => ?_),le_of_not_gt (fun he => ?_)⟩
    · apply exclude h ⟨998200000000000000, scale, 0, scale⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨by linarith,hx',hy,hy'⟩
    · apply exclude h ⟨0, scale, 0, 974000000000000000⟩ (by decide +kernel)
      norm_num [Rect.holds,val,scale] at *; exact ⟨hx,hx',hy,by linarith⟩

private theorem fits_disjoint {i j : Side} (hne : i ≠ j) {z : plane}
    (hi : fits i z) (hj : fits j z) : False := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [fits,toward] at hne hi hj <;> rcases hi with ⟨h₁,h₂⟩ <;> rcases hj with ⟨h₃,h₄⟩ <;>
    first | linarith | (rcases h₂ with ⟨_,h|h⟩ <;> linarith) |
      (rcases h₄ with ⟨_,h|h⟩ <;> linarith)

theorem lower_disjoint {i j : Side} (hne : i ≠ j) {z : plane}
    (hi : squareTiles.L i z) (hj : squareTiles.L j z) : False :=
  fits_disjoint hne (fits_leaf hi) (fits_leaf hj)

theorem lower_closure_disjoint {i j : Side} (hne : i ≠ j) {z : plane}
    (hi : z ∈ closure {w | squareTiles.L i w}) (hj : z ∈ closure {w | squareTiles.L j w}) :
    False := by
  apply fits_disjoint hne (z := z)
  · exact closure_minimal (fun _ hw => fits_leaf hw) (fits_closed i) hi
  · exact closure_minimal (fun _ hw => fits_leaf hw) (fits_closed j) hj

end Prism
