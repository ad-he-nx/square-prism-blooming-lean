module

public import Prism.Placement
public import Prism.Trajectory
public import Prism.Subdivision
public import Prism.Solid

/-! Labels for the material of the net, expressed in the Cartesian coordinates
of the plate containing the label. On the interior each hinge is assigned
to its adjacent strip. The closed panels retain multiple labels at hinges. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

inductive Label where
  | b (x y : ℝ)
  | u (i : Side) (x y : ℝ)
  | l (i : Side) (x y : ℝ)
  | e (i : Side) (d y : ℝ)
  | f (i : Side) (x d : ℝ)

def local3 (i : Side) (P : Pt) : Pt := ((G i P.X P.Y).1,(G i P.X P.Y).2,P.Z)

abbrev Scene := Side → Branch

def place (s : Scene) : Label → Pt
  | .b x y => base x y
  | .u i x y => local3 i ((s i).u.atXY x y)
  | .l i x y => local3 i ((s i).l.atXY x y)
  | .e i d y => local3 i ((s i).e.atXY d y)
  | .f i x d => local3 i ((s i).f.atXY x d)

def inside (D : Tiles) (h : ℝ) : Set Label := {z | match z with
  | .b x y => D.B (x,y)
  | .u i x y => uAt D i i x y
  | .l i x y => lAt D i x y
  | .e i d y => d ∈ Icc 0 h ∧ eMark (mate i) y
  | .f i x d => fMark i x ∧ d ∈ Icc 0 h}

def panel (p : Polygon) (z : ℝ × ℝ) := material p z ∨ ∃ e ∈ edgeList p, onEdge e z

def sheet (h : ℝ) : Set Label := {z | match z with
  | .b x y => panel root (x,y)
  | .u i x y => panel (U i) (G i x y)
  | .l i x y => panel (L i) (G i x y)
  | .e i d y => d ∈ Icc 0 h ∧ eIncl (mate i) y
  | .f i x d => fIncl i x ∧ d ∈ Icc 0 h}

def origin (h : ℝ) : Scene := fun _ => initial h
def spread (h : ℝ) : Scene := fun _ => finalPose h
def rigid (h : ℝ) (s : Scene) : Prop := ∀ i, (s i).Rigid h

def Unobstructed (D : Tiles) (h : ℝ) (s : Scene) : Prop := InjOn (place s) (inside D h)

def Blooms (D : Tiles) (h : ℝ) : Prop :=
  ∃ path : ℝ → Scene, (∀ i, Branch.Moves (fun t => path t i) interval) ∧
    path 0 = origin h ∧ path 1 = spread h ∧
    ∀ t ∈ interval, rigid h (path t) ∧ Unobstructed D h (path t)

end Prism
