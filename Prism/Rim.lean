module

public import Prism.Cuts

/-!
The four lower interfaces and three upper interfaces are open polygonal
chains. Each interface separates exactly two directed boundaries. All
other edges are explicitly assigned hinge intervals.
-/
@[expose] public noncomputable section
namespace Prism
namespace Poly

def chain (p : Polygon) : List Segment := List.zip p p.tail

def backwards (es : List Segment) : List Segment := es.reverse.map Prod.swap

/-- The lower leaf interfaces traversed with the lower leaf on the left. -/
def lowerArc (i : Side) : Polygon :=
  let p := if i.2 then lower3.tail ++ lower3.take 1 else lower0
  if i.1 then rotated p else p

/-- The two upper outer interfaces, oriented with the even leaf on the left. -/
def upperArc (b : Bool) : Polygon := (U (b,false)).tail

def sub (i : Side) : ℕ :=
  if i.2 then 75000000000000000 else 150000000000000000

def rim (i : Side) (t : ℕ) : Vertex :=
  let p := if i.2 then (t,0) else (0,t)
  if i.1 then turn p else p

/-- In coordinates G i x 0, E meets the root and U (mate i).
F meets the leaf L i and U i. The orientation is counterclockwise. -/
def edgeE (i : Side) : Segment :=
  (rim i (if i.2 then 0 else scale), rim i (sub i))

def edgeF (i : Side) : Segment :=
  (rim i (sub i), rim i (if i.2 then scale else 0))

def even₀ : Side := (false,false)
def odd₀ : Side := (false,true)
def even₁ : Side := (true,false)
def odd₁ : Side := (true,true)

theorem root_edges : edgeList root =
    [edgeE odd₀] ++ backwards (chain (lowerArc odd₀)) ++
    [edgeE even₁] ++ backwards (chain (lowerArc even₁)) ++
    [edgeE odd₁] ++ backwards (chain (lowerArc odd₁)) ++
    [edgeE even₀] ++ backwards (chain (lowerArc even₀)) := by
  decide +kernel

theorem lower_edges (i : Side) : edgeList (L i) =
    if i.2 then [edgeF i] ++ chain (lowerArc i)
    else chain (lowerArc i) ++ [edgeF i] := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem upper_even_edges (b : Bool) : edgeList (U (b,false)) =
    [edgeE (b,true)] ++ chain (upperArc b) ++ [edgeF (b,false)] := by
  cases b <;> decide +kernel

theorem upper_odd_edges (b : Bool) : edgeList (U (b,true)) =
    (if b then backwards (chain spine) else chain spine) ++
    [edgeE (b,false)] ++ backwards (chain (upperArc b)) ++ [edgeF (b,true)] := by
  cases b <;> decide +kernel

theorem rim_E (i : Side) : edgeE i ∈ edgeList root ∧ edgeE i ∈ edgeList (U (mate i)) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem rim_F (i : Side) : edgeF i ∈ edgeList (L i) ∧ edgeF i ∈ edgeList (U i) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

def splitMark (i : Side) : ℝ := if i.2 then 3/40 else 3/20

def eMark (i : Side) (x : ℝ) : Prop :=
  if i.2 then 0 < x ∧ x < splitMark i else splitMark i < x ∧ x < 1

def fMark (i : Side) (x : ℝ) : Prop :=
  if i.2 then splitMark i < x ∧ x < 1 else 0 < x ∧ x < splitMark i

def eIncl (i : Side) (x : ℝ) : Prop :=
  if i.2 then 0 ≤ x ∧ x ≤ splitMark i else splitMark i ≤ x ∧ x ≤ 1

def fIncl (i : Side) (x : ℝ) : Prop :=
  if i.2 then splitMark i ≤ x ∧ x ≤ 1 else 0 ≤ x ∧ x ≤ splitMark i

theorem marks_internal (i : Side) : eMark i (E i) ∧ fMark i F := by
  rcases i with ⟨a,b⟩
  cases b <;> norm_num [eMark,fMark,E,F,splitMark]

theorem rim_partition (i : Side) (x : ℝ) :
    (eIncl i x ∨ fIncl i x ↔ 0 ≤ x ∧ x ≤ 1) ∧
    (eIncl i x ∧ fIncl i x ↔ x = splitMark i) := by
  rcases i with ⟨a,b⟩
  cases b <;> norm_num [eIncl,fIncl,splitMark] <;> grind

/-- The endpoints of the longitudinal cut, in the same coordinates
as the motions of the panels. -/
theorem rim_endpoints (i : Side) :
    point (edgeE i).1 = G i (if i.2 then 0 else 1) 0 ∧
    point (edgeE i).2 = G i (splitMark i) 0 ∧
    point (edgeF i).1 = G i (splitMark i) 0 ∧
    point (edgeF i).2 = G i (if i.2 then 1 else 0) 0 := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [point, edgeE, edgeF, G, splitMark, sub, rim, turn, val, scale]

private theorem on_G {i : Side} {e : Segment} {a b : ℝ}
    (hs : point e.1 = G i a 0) (ht : point e.2 = G i b 0) (z : plane) :
    onEdge e z ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = G i ((1-t)*a+t*b) 0 := by
  have he (t : ℝ) :
      ((1-t)*val e.1.1 + t*val e.2.1, (1-t)*val e.1.2 + t*val e.2.2) =
        G i ((1-t)*a+t*b) 0 := by
    change ((1-t)*(point e.1).1 + t*(point e.2).1,
      (1-t)*(point e.1).2 + t*(point e.2).2) = _
    rw [hs,ht]
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [G] <;> ring
  simp only [onEdge, he]

private theorem segment_E (i : Side) (x : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*(if i.2 then 0 else 1) + t*splitMark i) ↔
      eIncl i x := by
  rcases i with ⟨a,b⟩
  cases b <;> simp only [eIncl, splitMark, Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · rintro ⟨t,ht,ht',rfl⟩; constructor <;> linarith
    · rintro ⟨hx,hx'⟩
      exact ⟨(1-x)*20/17, by linarith, by linarith, by ring⟩
  · constructor
    · rintro ⟨t,ht,ht',rfl⟩; constructor <;> linarith
    · rintro ⟨hx,hx'⟩
      exact ⟨x*40/3, by linarith, by linarith, by ring⟩

private theorem segment_F (i : Side) (x : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*splitMark i + t*(if i.2 then 1 else 0)) ↔
      fIncl i x := by
  rcases i with ⟨a,b⟩
  cases b <;> simp only [fIncl, splitMark, Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · rintro ⟨t,ht,ht',rfl⟩; constructor <;> linarith
    · rintro ⟨hx,hx'⟩
      exact ⟨1-x*20/3, by linarith, by linarith, by ring⟩
  · constructor
    · rintro ⟨t,ht,ht',rfl⟩; constructor <;> linarith
    · rintro ⟨hx,hx'⟩
      exact ⟨(40*x-3)/37, by linarith, by linarith, by ring⟩

theorem on_edgeE (i : Side) (z : plane) :
    onEdge (edgeE i) z ↔ ∃ x, eIncl i x ∧ z = G i x 0 := by
  rw [on_G (rim_endpoints i).1 (rim_endpoints i).2.1]
  constructor
  · rintro ⟨t,ht,ht',h⟩
    exact ⟨_,(segment_E i _).mp ⟨t,ht,ht',rfl⟩,h⟩
  · rintro ⟨x,h,rfl⟩
    obtain ⟨t,ht,ht',rfl⟩ := (segment_E i x).mpr h
    exact ⟨t,ht,ht',rfl⟩

theorem on_edgeF (i : Side) (z : plane) :
    onEdge (edgeF i) z ↔ ∃ x, fIncl i x ∧ z = G i x 0 := by
  rw [on_G (rim_endpoints i).2.2.1 (rim_endpoints i).2.2.2]
  constructor
  · rintro ⟨t,ht,ht',h⟩
    exact ⟨_,(segment_F i _).mp ⟨t,ht,ht',rfl⟩,h⟩
  · rintro ⟨x,h,rfl⟩
    obtain ⟨t,ht,ht',rfl⟩ := (segment_F i x).mpr h
    exact ⟨t,ht,ht',rfl⟩

end Poly
end Prism
