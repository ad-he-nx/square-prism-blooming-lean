module

public import Prism.Simple
public import Prism.Separate
public import Prism.Realization

/-! Exact certificates for the cap cuts, including the combinatorial
path through the vertical strips. No floating point arithmetic is used. -/
@[expose] public noncomputable section
namespace Prism.Poly

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem lowerArc_proper (i : Side) :
    ProperArc (lowerArc i) (edgeF i).2 (edgeF i).1 := by
  apply proper_of_cert
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem upperArc_proper (b : Bool) :
    ProperArc (upperArc b) (edgeE (b,true)).2 (edgeF (b,false)).1 := by
  apply proper_of_cert
  cases b <;> decide +kernel

def V : Vertex := (scale,0)
def W : Vertex := (0,scale)
def O : Vertex := (0,0)
def P : Vertex := (scale,scale)

theorem spine_proper : ProperArc spine V W := proper_of_cert (by decide +kernel)

theorem lowerArc_separate {i j : Side} (hne : i ≠ j) :
    Disjoint (support (lowerArc i)) (support (lowerArc j)) := by
  apply disjoint_of_check
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact (hne rfl).elim | decide +kernel

theorem upperArc_separate :
    Disjoint (support (upperArc false)) (support (upperArc true)) :=
  disjoint_of_check (by decide +kernel)

theorem spine_separate (b : Bool) : Disjoint (support (upperArc b)) (support spine) := by
  apply disjoint_of_check
  cases b <;> decide +kernel

theorem root_face : ProperFace root := face_of_cert (by decide +kernel)

theorem leaf_face (i : Side) : ProperFace (L i) := by
  apply face_of_cert
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem upper_face (i : Side) : ProperFace (U i) := by
  apply face_of_cert
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

/-- Traversal in projection. We follow one vertical cut between every
two successive cap arcs, as well as a vertical cut at each end. -/
def tour : List Polygon := [
  lowerArc even₀, (upperArc false).reverse, (lowerArc odd₀).reverse, spine,
  lowerArc odd₁, upperArc true, (lowerArc even₁).reverse]

def visits : List Vertex := [O, (edgeF even₀).1, (edgeF odd₀).1, V, W,
  (edgeF odd₁).1, (edgeF even₁).1, P]

theorem visits_once :
    visits.Nodup ∧ visits.length = 8 ∧
    tour.map List.head? = visits.dropLast.map some ∧
    tour.map List.getLast? = visits.tail.map some ∧
    visits = [O, (0,150000000000000000), (75000000000000000,0), V, W,
      (925000000000000000,scale), (scale,850000000000000000), P] := by
  decide +kernel

end Prism.Poly
