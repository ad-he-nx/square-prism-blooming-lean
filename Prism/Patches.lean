module

public import Prism.Layout
public import Prism.AngleTest
@[expose] public noncomputable section
namespace Prism
open AngleTest

/-- Bounding rectangles in the chart of the relevant branch. -/
def remoteX (a : Bool) (x : ℝ) : Prop :=
  if a then 0.24 ≤ x ∧ x ≤ 0.26 else 0.30 ≤ x ∧ x ≤ 0.71

/-- All the local material inclusions used by the dynamical argument.
For each oblique ray test, the axes are ordered with the horizontal
coordinate first, and point into the square from the corner under test. -/
structure Patches (D : Tiles) : Prop where
  coreL : ∀ i x y, 0.039 ≤ x → x ≤ 0.221 → 0.037*S^2 < y → y ≤ 0.018 → lAt D i x y
  coreU : ∀ i x y, 0.039 ≤ x → x ≤ 0.221 → 0.037*S^2 < y → y ≤ 0.018 → uAt D i (mate i) x y
  baseE : ∀ i x y, |x-E i| ≤ 0.005 → 0 < y → y < 0.037*S^2 → bAt D i x y
  mateE : ∀ i x y, |x-E i| ≤ 0.005 → 0 < y → y ≤ 0.018 → uAt D i (mate i) x y
  leafF : ∀ i x y, |x-F| ≤ 0.005 → 0 < y → y ≤ 0.018 → lAt D i x y
  parentF : ∀ i x y, |x-F| ≤ 0.005 → 0 < y → y < 0.037*S^2 → uAt D i i x y
  remoteL : ∀ i a x y, remoteX a x → 0.002*S^2 ≤ y → y ≤ 0.025 → lAt D i x y
  remoteU : ∀ i a x y, remoteX a x → 0.002*S^2 ≤ y → y ≤ 0.025 → uAt D i (other i a) x y
  root : ∀ (i : Side) x y, lowerRoot i.2 x y → bAt D i x y
  tip : ∀ (i : Side) x y, lowerTip i.2 x y → lAt D i x y
  primaryEven : ∀ b x y, primaryH x y → uAt D (b,false) (b,false) y x
  primaryOdd : ∀ b x y, primaryV x y → uAt D (b,false) (b,true) y x
  otherEven : ∀ b x y, otherH x y → uAt D (b,false) (b,false) y (1-x)
  otherOdd : ∀ b x y, otherV x y → uAt D (b,false) (!b,true) y (1-x)

theorem Patches.cylinder {D : Tiles} (h : Patches D) (i : Side) (y : ℝ) (hy : 0 < y)
    (hy' : y ≤ 1/1000000000000) :
    bAt D i (E i) y ∧ uAt D i (mate i) (E i) y ∧ uAt D i i F y ∧ lAt D i F y := by
  have ht : y < 0.037*S^2 := by unfold S; linarith
  have hs : y ≤ 0.018 := by linarith
  exact ⟨h.baseE i _ _ (by norm_num) hy ht, h.mateE i _ _ (by norm_num) hy hs,
    h.parentF i _ _ (by norm_num) hy ht, h.leafF i _ _ (by norm_num) hy hs⟩
end Prism
