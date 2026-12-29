module

public import Prism.Positive
public import Prism.SquareSum

/-!
The explicit lists do more than verify isolated test rectangles.
Every material point of either open cap away from the prescribed cuts
belongs to exactly one plate. No two plate interiors overlap.
-/
@[expose] public noncomputable section
namespace Prism.Poly

def off (es : List Segment) (z : plane) : Prop := ∀ e ∈ es, ¬onEdge e z

theorem on_swap (e : Segment) (z : plane) : onEdge e.swap z ↔ onEdge e z := by
  constructor <;> rintro ⟨t,h₁,h₂,rfl⟩ <;> refine ⟨1-t,by linarith,by linarith,?_⟩ <;>
    simp only [Prod.fst_swap,Prod.snd_swap,Prod.mk.injEq] <;> constructor <;> ring

theorem off_append {es fs : List Segment} {z : plane} :
    off (es ++ fs) z ↔ off es z ∧ off fs z := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h,k⟩ e he
    exact (List.mem_append.mp he).elim (h e) (k e)

theorem off_backwards {es : List Segment} {z : plane} :
    off (backwards es) z ↔ off es z := by
  constructor
  · intro h e he h'
    exact h e.swap (List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩)
      ((on_swap e z).mpr h')
  · intro h e he h'
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h f (List.mem_reverse.mp hf) ((on_swap f z).mp h')

theorem off_chain {p : Polygon} {z : plane} :
    off (chain p) z ↔ z ∉ support p := by
  simp [off,support]

theorem off_E {z : plane} (hz : square z) (i : Side) : off [edgeE i] z := by
  intro e he h
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨x,_,rfl⟩ := (on_edgeE i z).mp h
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> norm_num [square,G] at hz

theorem off_F {z : plane} (hz : square z) (i : Side) : off [edgeF i] z := by
  intro e he h
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨x,_,rfl⟩ := (on_edgeF i z).mp h
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> norm_num [square,G] at hz

def lowerPiece : Option Side → Polygon
  | none => root
  | some i => L i

def awayLower (z : plane) := ∀ i, z ∉ support (lowerArc i)
def awayUpper (z : plane) := z ∉ support spine ∧ ∀ b, z ∉ support (upperArc b)

theorem lower_off {z : plane} (hz : square z) (ha : awayLower z)
    (j : Option Side) : off (edgeList (lowerPiece j)) z := by
  cases j with
  | none =>
    rw [lowerPiece,root_edges]
    simp only [off_append,off_backwards,off_chain]
    exact ⟨⟨⟨⟨⟨⟨⟨off_E hz _,ha _⟩,off_E hz _⟩,ha _⟩,off_E hz _⟩,ha _⟩,off_E hz _⟩,ha _⟩
  | some i =>
    rw [lowerPiece,lower_edges]
    split <;> rw [off_append]
    · exact ⟨off_F hz _, off_chain.mpr (ha i)⟩
    · exact ⟨off_chain.mpr (ha i), off_F hz _⟩

theorem upper_off {z : plane} (hz : square z) (ha : awayUpper z)
    (i : Side) : off (edgeList (U i)) z := by
  rcases i with ⟨a,b⟩
  cases b
  · rw [upper_even_edges,off_append,off_append]
    exact ⟨⟨off_E hz _,off_chain.mpr (ha.2 a)⟩,off_F hz _⟩
  · rw [upper_odd_edges,off_append,off_append,off_append,off_backwards]
    refine ⟨⟨⟨?_,off_E hz _⟩,off_chain.mpr (ha.2 a)⟩,off_F hz _⟩
    split
    · exact off_backwards.mpr (off_chain.mpr ha.1)
    · exact off_chain.mpr ha.1

theorem avoid_upper_overlap {i j : Side} {z : plane} (hi : material (U i) z)
    (hj : material (U j) z) : i = j := by
  have hz := hi.1
  have h := totalUpper hz
  have a := upper_nonneg even₀ hz
  have b := upper_nonneg odd₀ hz
  have c := upper_nonneg even₁ hz
  have d := upper_nonneg odd₁ hz
  have e := hi.2.2
  have f := hj.2.2
  simp only [even₀,even₁,odd₀,odd₁] at h a b c d
  rcases i with ⟨u,v⟩
  rcases j with ⟨s,t⟩
  cases u <;> cases v <;> cases s <;> cases t <;> first | rfl | omega

theorem root_leaf_disjoint {i : Side} {z : plane} (hi : material (L i) z)
    (hb : material root z) : False := by
  have hz := hi.1
  have h := totalLower hz
  have a := lower_nonneg even₀ hz
  have b := lower_nonneg odd₀ hz
  have c := lower_nonneg even₁ hz
  have d := lower_nonneg odd₁ hz
  have e := hi.2.2
  have f := hb.2.2
  simp only [even₀,even₁,odd₀,odd₁] at h a b c d
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> omega

theorem avoid_lower_overlap {i j : Option Side} {z : plane}
    (hi : material (lowerPiece i) z) (hj : material (lowerPiece j) z) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (root_leaf_disjoint (i := j) hj hi).elim
  | some i =>
    cases j with
    | none => exact (root_leaf_disjoint (i := i) hi hj).elim
    | some j =>
      by_cases h : i = j
      · rw [h]
      · exact (lower_disjoint h hi hj).elim

theorem upper_partition {z : plane} (hz : square z) (ha : awayUpper z) :
    ∃! i : Side, material (U i) z := by
  have he : ∃ i : Side, winding (U i) z = 1 := by
    by_contra! h
    have H := totalUpper hz
    have a := upper_nonneg even₀ hz
    have b := upper_nonneg odd₀ hz
    have c := upper_nonneg even₁ hz
    have d := upper_nonneg odd₁ hz
    have h₁ := h even₀
    have h₂ := h odd₀
    have h₃ := h even₁
    have h₄ := h odd₁
    omega
  obtain ⟨i,hi⟩ := he
  have hmi : material (U i) z := ⟨hz,upper_off hz ha i,hi⟩
  exact ⟨i,hmi,fun _ hj => avoid_upper_overlap hj hmi⟩

theorem lower_partition {z : plane} (hz : square z) (ha : awayLower z) :
    ∃! j : Option Side, material (lowerPiece j) z := by
  have he : ∃ j : Option Side, winding (lowerPiece j) z = 1 := by
    by_contra! h
    have H := totalLower hz
    have a := lower_nonneg even₀ hz
    have b := lower_nonneg odd₀ hz
    have c := lower_nonneg even₁ hz
    have d := lower_nonneg odd₁ hz
    have e := root_nonneg hz
    have h₀ : winding root z ≠ 1 := h none
    have h₁ : winding (L even₀) z ≠ 1 := h (some even₀)
    have h₂ : winding (L odd₀) z ≠ 1 := h (some odd₀)
    have h₃ : winding (L even₁) z ≠ 1 := h (some even₁)
    have h₄ : winding (L odd₁) z ≠ 1 := h (some odd₁)
    omega
  obtain ⟨i,hi⟩ := he
  have hmi : material (lowerPiece i) z := ⟨hz,lower_off hz ha i,hi⟩
  exact ⟨i,hmi,fun _ hj => avoid_lower_overlap hj hmi⟩

end Prism.Poly
