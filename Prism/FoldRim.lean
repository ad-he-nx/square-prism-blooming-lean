module

public import Prism.FoldChart
public import Prism.HingeGlue

/-! A point in the relative interior of one horizontal hinge sees
exactly its adjacent panel on that square. The slit endpoints,
side corners and panel cut arcs are excluded. -/
@[expose] public noncomputable section
namespace Prism.Folded
open Set Poly

variable {i : Side} {a : Bool} {x : ℝ}

private theorem forbid (hm : stripMark i a x) {j : Side} {y : ℝ}
    (hy : y = 0 ∨ y = 1 ∨ y = splitMark j) : G i x 0 ≠ G j y 0 := by
  intro he
  obtain ⟨rfl,rfl⟩ := same_side hm he
  obtain ⟨h0,h1,hn⟩ := mark_range hm
  exact hy.elim h0.ne' (fun h => h.elim h1.ne hn)

theorem marked_lower (hm : stripMark i a x) : awayLower (G i x 0) := by
  intro j hj
  rcases (lowerArc_proper j).interior _ hj with h|h|h
  · rw [(rim_endpoints j).2.2.2] at h
    exact forbid hm (by split <;> simp) h
  · rw [(rim_endpoints j).2.2.1] at h
    exact forbid hm (by simp) h
  · exact rim_not_open i x h

theorem marked_upper (hm : stripMark i a x) : awayUpper (G i x 0) := by
  constructor
  · intro hs
    rcases spine_proper.interior _ hs with h|h|h
    · have hV : point V = G (false,true) 1 0 := by norm_num [point,V,G,val,scale]
      rw [hV] at h
      exact forbid hm (by simp) h
    · have hW : point W = G (false,false) 1 0 := by norm_num [point,W,G,val,scale]
      rw [hW] at h
      exact forbid hm (by simp) h
    · exact rim_not_open i x h
  · intro b hb
    rcases (upperArc_proper b).interior _ hb with h|h|h
    · rw [(rim_endpoints (b,true)).2.1] at h
      exact forbid hm (by simp) h
    · rw [(rim_endpoints (b,false)).2.2.1] at h
      exact forbid hm (by simp) h
    · exact rim_not_open i x h

private theorem avoidE {T : Type} (A : Side → Bool → T) (hm : stripMark i a x)
    (j : Side) (hne : A j false ≠ A i a) : off [edgeE j] (G i x 0) := by
  intro e he ho
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨y,hy,eq⟩ := (on_edgeE j _).mp ho
  obtain ⟨rfl,rfl,_⟩ := same_strip (b := false) hm hy eq
  exact hne rfl

private theorem avoidF {T : Type} (A : Side → Bool → T) (hm : stripMark i a x)
    (j : Side) (hne : A j true ≠ A i a) : off [edgeF j] (G i x 0) := by
  intro e he ho
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨y,hy,eq⟩ := (on_edgeF j _).mp ho
  obtain ⟨rfl,rfl,_⟩ := same_strip (b := true) hm hy eq
  exact hne rfl

theorem lower_at_mark {j : Option Side} (hm : stripMark i a x)
    (hp : panel (lowerPiece j) (G i x 0)) : j = foot i a := by
  by_contra hn
  rcases hp with h|⟨e,he,h⟩
  · exact rim_not_open i x h.1
  suffices off (edgeList (lowerPiece j)) (G i x 0) from this e he h
  have ha := marked_lower hm
  cases j with
  | none =>
    rw [lowerPiece,root_edges]
    simp only [off_append,off_backwards,off_chain]
    exact ⟨⟨⟨⟨⟨⟨⟨avoidE foot hm _ hn,ha _⟩,avoidE foot hm _ hn⟩,ha _⟩,avoidE foot hm _ hn⟩,
      ha _⟩,avoidE foot hm _ hn⟩,ha _⟩
  | some j =>
    rw [lowerPiece,lower_edges]
    split <;> rw [off_append]
    · exact ⟨avoidF foot hm j hn,off_chain.mpr (ha j)⟩
    · exact ⟨off_chain.mpr (ha j),avoidF foot hm j hn⟩

theorem upper_at_mark {j : Side} (hm : stripMark i a x)
    (hp : panel (U j) (G i x 0)) : j = head i a := by
  by_contra hn
  rcases hp with h|⟨e,he,h⟩
  · exact rim_not_open i x h.1
  suffices off (edgeList (U j)) (G i x 0) from this e he h
  have ha := marked_upper hm
  rcases j with ⟨b,c⟩
  cases c
  · rw [upper_even_edges,off_append,off_append]
    exact ⟨⟨avoidE head hm _ hn,off_chain.mpr (ha.2 b)⟩,avoidF head hm _ hn⟩
  · rw [upper_odd_edges,off_append,off_append,off_append,off_backwards]
    refine ⟨⟨⟨?_,avoidE head hm _ hn⟩,off_chain.mpr (ha.2 b)⟩,avoidF head hm _ hn⟩
    split
    · exact off_backwards.mpr (off_chain.mpr ha.1)
    · exact off_chain.mpr ha.1

theorem hinge_lower {h : ℝ} (hm : stripMark i a x) :
    Glued h ((Slot.strip i a x 0).label h) ((Slot.lower (foot i a) (G i x 0)).label h) := by
  have inc := mark_incl hm
  cases a
  · have he : eIncl (mate (mate i)) x := by rw [twice]; exact inc
    have hg : Glued h (.e (mate i) 0 x) (.b (G (mate i) 0 x).1 (G (mate i) 0 x).2) := .be _ _ he
    rw [swap] at hg
    exact hg
  · simp only [foot,ite_true,Slot.label,invert,sub_zero]
    exact .fl _ _ inc

theorem hinge_upper {h : ℝ} (hm : stripMark i a x) :
    Glued h ((Slot.strip i a x h).label h) ((Slot.upper (head i a) (G i x 0)).label h) := by
  have inc := mark_incl hm
  cases a
  · have eq : chart (mate i) (G i x 0) = (0,x) := by rw [← swap i x 0,invert]
    simp only [head,Bool.false_eq_true,ite_false,Slot.label,eq]
    exact .eu _ _ (by rw [twice]; exact inc)
  · simp only [head,ite_true,Slot.label,invert,sub_self]
    exact .uf _ _ inc

end Prism.Folded
