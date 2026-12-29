module

public import Prism.Layout

@[expose] public noncomputable section
namespace Prism
open Set Filter Topology

abbrev Joint := Turn × Turn
def rotate (j : Joint) : ℝ × ℝ :=
  (j.1.s*j.2.s - j.1.c*j.2.c, -(j.1.s*j.2.c + j.1.c*j.2.s))

structure Joint.Legal (j : Joint) : Prop where
  left : j.1.Valid
  right : j.2.Valid
  lpos : j.1.u ∈ Ioo (0:ℝ) 4
  rpos : j.2.u ∈ Ioo (0:ℝ) 4

def Joint.Clear (j : Joint) (h ℓ : ℝ) : Prop :=
  ∀ x y, x ∈ Ioo (0:ℝ) ℓ → y ∈ Ioo (0:ℝ) ℓ →
    ¬ (x = h*j.1.c+(rotate j).1*y ∧ 0 = h*j.1.s+(rotate j).2*y)

def clip (j : Joint) : Turn :=
  if j.1.u + j.2.u ≤ 2 then (0,1,0)
  else if j.1.u + j.2.u ≤ 4 then (1-(rotate j).1,rotate j)
  else if j.1.u + j.2.u ≤ 6 then (3+(rotate j).1,rotate j)
  else (4,1,0)

def act (h : ℝ) (j : Joint) : Step := (clip j,rotate j,h*j.1.c,h*j.1.s)

end Prism
