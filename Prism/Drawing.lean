module

public import Prism.PlaneNet
public import Prism.Folded
public import Prism.Bank

@[expose] public noncomputable section
namespace Prism
open Set Poly

theorem leafSeparation : Flat.DisjointLeaves := by
  intro i j z hi hj
  by_contra hn
  exact lower_closure_disjoint hn ((leaf_panel i z).mp hi) ((leaf_panel j z).mp hj)

theorem spread_exact {h : ℝ} (hh : 0 < h) {a b : Label} (ha : a ∈ sheet h) (hb : b ∈ sheet h) :
    place (spread h) a = place (spread h) b ↔ Glued h a b :=
  Flat.exactLayout leafSeparation hh ha hb

theorem ends {h : ℝ} (hh : 0 < h) : Unobstructed squareTiles h (spread h) := by
  intro a ha b hb he
  have g := (spread_exact hh (inside_sheet h ha) (inside_sheet h hb)).mp he
  exact starts hh ha hb (g.eval (origin_rigid h))

end Prism
