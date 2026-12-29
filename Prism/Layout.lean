module

public import Prism.Base

@[expose] public noncomputable section
namespace Prism
open Set Filter Topology

/-- The interiors of the rigid parts of the two bases in material coordinates. -/
structure Tiles where
  B : ℝ × ℝ → Prop
  U : Side → ℝ × ℝ → Prop
  L : Side → ℝ × ℝ → Prop

def bAt (D : Tiles) (i : Side) (x y : ℝ) : Prop := D.B (G i x y)
def lAt (D : Tiles) (i : Side) (x y : ℝ) : Prop := D.L i (G i x y)
def uAt (D : Tiles) (i j : Side) (x y : ℝ) : Prop := D.U j (G i x y)
def other (i : Side) (a : Bool) : Side := if a then adj i else opp i

/-- The points that we compare are material interiors, including the two
transverse segments across connecting strips whose ends lie on uncut hinges. -/
structure Safe (D : Tiles) (i : Side) (a : Bool) (p q r v : Step) : Prop where
  uu : ∀ x y X Y, uAt D i i x y → uAt D i (mate i) X Y →
    up p x y ≠ sideUp r X Y
  uf : ∀ x y X Y, uAt D i i x y → uAt D i (other i a) X Y →
    up p x y ≠ farUp a v X Y
  lb : ∀ x y X Y, lAt D i x y → bAt D i X Y → lo p q x y ≠ base X Y
  lf : ∀ x y X Y, lAt D i x y → uAt D i (other i a) X Y →
    lo p q x y ≠ farUp a v X Y
  lu : ∀ x y X Y, lAt D i x y → uAt D i (mate i) X Y →
    lo p q x y ≠ sideUp r X Y
  bu : ∀ x y X Y, bAt D i x y → uAt D i (mate i) X Y →
    base x y ≠ sideUp r X Y
  fu : ∀ t X Y, t ∈ Icc (0:ℝ) 1 → uAt D i (mate i) X Y →
    seg (up p F 0) (lo p q F 0) t ≠ sideUp r X Y
  el : ∀ t X Y, t ∈ Icc (0:ℝ) 1 → lAt D i X Y →
    seg (base (E i) 0) (sideUp r (E i) 0) t ≠ lo p q X Y

end Prism
