module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace Prism
open Set Filter Topology

abbrev S : ℝ := 1/100000
abbrev C : ℝ := Real.sqrt (1-S^2)
abbrev cut : ℝ := 1-C
abbrev mu : ℝ := 1/30

/-- A non-wrapping parameter, cosine and sine. The parameter is 0,1,2,3,4
at the successive quarter turns. -/
abbrev Turn := ℝ × ℝ × ℝ
def Turn.u (p : Turn) := p.1
def Turn.c (p : Turn) := p.2.1
def Turn.s (p : Turn) := p.2.2
structure Turn.Valid (p : Turn) : Prop where
  hu : p.u ∈ Icc (0:ℝ) 4
  unit : p.c^2 + p.s^2 = 1
  first : p.u ≤ 2 → p.c = 1-p.u ∧ 0 ≤ p.s
  second : 2 ≤ p.u → p.c = p.u-3 ∧ p.s ≤ 0

/-- The effective clipped turn, actual rotation, and offset of a pair of hinges. -/
abbrev Step := Turn × (ℝ × ℝ) × (ℝ × ℝ)
def Step.t (p : Step) : Turn := p.1
def Step.c (p : Step) : ℝ := p.2.1.1
def Step.s (p : Step) : ℝ := p.2.1.2
def Step.x (p : Step) : ℝ := p.2.2.1
def Step.z (p : Step) : ℝ := p.2.2.2
def pureStep (p : Turn) : Step := (p,(p.c,p.s),(0,0))
structure Step.OK (p : Step) (ε : ℝ) : Prop where
  valid : p.t.Valid
  unit : p.c^2 + p.s^2 = 1
  hc : |p.c-p.t.c| ≤ ε
  hs : |p.s-p.t.s| ≤ ε
  hx : |p.x| ≤ ε
  hz : |p.z| ≤ ε
/-- Each branch is specified by its corner (false for the origin)
and whether its first hinge side is vertical. -/
abbrev Side := Bool × Bool
def mate (i : Side) : Side := (i.1, !i.2)
def opp (i : Side) : Side := (!i.1, i.2)
def adj (i : Side) : Side := (!i.1, !i.2)
def G (i : Side) (x y : ℝ) : ℝ × ℝ :=
  if i.1 then (if i.2 then (1-x,1-y) else (1-y,1-x))
  else if i.2 then (x,y) else (y,x)
def E (i : Side) : ℝ := if i.2 then 1/20 else 1/5
abbrev F : ℝ := 1/10

/-- Cartesian coordinates in the frame of the branch under examination. -/
abbrev Pt := ℝ × ℝ × ℝ
def Pt.X (z : Pt) : ℝ := z.1
def Pt.Y (z : Pt) : ℝ := z.2.1
def Pt.Z (z : Pt) : ℝ := z.2.2
def up (p : Step) (x y : ℝ) : Pt :=
  (p.c*x + p.x, y, p.s*x + p.z)
def lo (p q : Step) (x y : ℝ) : Pt :=
  (p.c*x + p.s*(q.s*y+q.z) + p.x, q.c*y+q.x, p.s*x-p.c*(q.s*y+q.z)+p.z)
def base (x y : ℝ) : Pt := (x,y,0)
def sideUp (r : Step) (x y : ℝ) : Pt :=
  (x, r.c*y+r.x, r.s*y+r.z)
def farUp (a : Bool) (v : Step) (x y : ℝ) : Pt :=
  if a then (x,1-(v.c*(1-y)+v.x),v.s*(1-y)+v.z)
  else (1-(v.c*(1-x)+v.x),y,v.s*(1-x)+v.z)
def across (r : Step) (P : Pt) : ℝ := r.c*(P.Y-r.x)+r.s*(P.Z-r.z)
def height (r : Step) (P : Pt) : ℝ := r.c*(P.Z-r.z)-r.s*(P.Y-r.x)
def mark (p q r : Step) : ℝ := height r (lo p q (13/100) ((13/100)*mu))
def seg (a b : Pt) (u : ℝ) : Pt :=
  ((1-u)*a.X+u*b.X,(1-u)*a.Y+u*b.Y,(1-u)*a.Z+u*b.Z)

end Prism
