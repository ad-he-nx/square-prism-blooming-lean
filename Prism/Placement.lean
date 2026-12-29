module

public import Prism.Direction

/-! Independent rigid poses in the local Cartesian chart of one branch.
Planar coordinates at hinge lines are evaluated by affine extension. -/

@[expose] public noncomputable section
namespace Prism

structure Plane where
  o : Pt
  u : Pt
  v : Pt

def Plane.atXY (p : Plane) (x y : ℝ) : Pt :=
  (p.o.X + x*p.u.X + y*p.v.X, p.o.Y + x*p.u.Y + y*p.v.Y, p.o.Z + x*p.u.Z + y*p.v.Z)

def Plane.rigid (p : Plane) : Prop :=
  p.u.X^2+p.u.Y^2+p.u.Z^2=1 ∧ p.v.X^2+p.v.Y^2+p.v.Z^2=1 ∧
  p.u.X*p.v.X+p.u.Y*p.v.Y+p.u.Z*p.v.Z=0

structure Branch where
  e : Plane
  u : Plane
  f : Plane
  l : Plane

def Branch.Rigid (b : Branch) (h : ℝ) : Prop :=
  b.e.rigid ∧ b.u.rigid ∧ b.f.rigid ∧ b.l.rigid ∧
  (∀ y, b.e.atXY 0 y = base 0 y) ∧ (∀ y, b.e.atXY h y = b.u.atXY 0 y) ∧
  (∀ x, b.u.atXY x 0 = b.f.atXY x 0) ∧ (∀ x, b.f.atXY x h = b.l.atXY x 0)

def Plane.Moves (p : ℝ → Plane) (I : Set ℝ) : Prop :=
  ContinuousOn (fun t => (p t).o) I ∧
  ContinuousOn (fun t => (p t).u) I ∧ ContinuousOn (fun t => (p t).v) I

def Branch.Moves (b : ℝ → Branch) (I : Set ℝ) : Prop :=
  Plane.Moves (fun t => (b t).e) I ∧ Plane.Moves (fun t => (b t).u) I ∧
  Plane.Moves (fun t => (b t).f) I ∧ Plane.Moves (fun t => (b t).l) I

def initial (h : ℝ) : Branch :=
  ⟨⟨(0,0,0),(0,0,1),(0,1,0)⟩, ⟨(0,0,h),(1,0,0),(0,1,0)⟩,
   ⟨(0,0,h),(1,0,0),(0,0,-1)⟩, ⟨(0,0,0),(1,0,0),(0,1,0)⟩⟩

def finalPose (h : ℝ) : Branch :=
  ⟨⟨(0,0,0),(-1,0,0),(0,1,0)⟩, ⟨(-h,0,0),(-1,0,0),(0,1,0)⟩,
   ⟨(-h,0,0),(-1,0,0),(0,-1,0)⟩, ⟨(-h,-h,0),(-1,0,0),(0,-1,0)⟩⟩

def Branch.A (b : Branch) : Dir := (b.e.u.X,b.e.u.Z)
def Branch.B (b : Branch) : Dir := (b.u.u.X,b.u.u.Z)
def Branch.J (b : Branch) : Dir := (b.f.v.Y,b.u.u.Z*b.f.v.X-b.u.u.X*b.f.v.Z)
def Branch.K (b : Branch) : Dir := (b.l.v.Y,b.u.u.Z*b.l.v.X-b.u.u.X*b.l.v.Z)

/-- Only the rotation and offset of a step are needed to express a placement. -/
def raw (h : ℝ) (A B : Dir) : Step := ((0,1,0),B,h*A.1,h*A.2)

end Prism
