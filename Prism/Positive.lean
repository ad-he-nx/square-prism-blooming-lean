module

public import Prism.Sweep
public import Prism.Rim
-- The kernel must unfold insertionSort and orderedInsert in the certificates below.
import all Mathlib.Data.List.Sort

@[expose] public noncomputable section
namespace Prism.Poly

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem upper_nonneg (i : Side) {z : plane} (hz : square z) :
    0 ≤ winding (U i) z := by
  apply Sweep.winding_nonneg _ hz
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem lower_nonneg (i : Side) {z : plane} (hz : square z) :
    0 ≤ winding (L i) z := by
  apply Sweep.winding_nonneg _ hz
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem root_nonneg {z : plane} (hz : square z) :
    0 ≤ winding root z := Sweep.winding_nonneg (by decide +kernel) hz

end Prism.Poly
