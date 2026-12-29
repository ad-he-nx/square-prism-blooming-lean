module

public import Prism.Base

/-! A disk together with its distinguished boundary. The reference square
has the product topology. -/
@[expose] public noncomputable section
namespace Prism
open Set

abbrev Sq := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def IsDisk (D B : Set (ℝ × ℝ)) : Prop :=
  ∃ e : (↥Sq) ≃ₜ (↥D), (fun z : ↥Sq => (e z).val) '' {z : ↥Sq | z.val ∈ frontier Sq} = B

end Prism
