module

public import Prism.Scene

/-! The exact identifications of the closed panels. A strip includes its
four corners. At a shared corner more than two panel labels may coincide. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

inductive Glued (h : ℝ) : Label → Label → Prop
  | be (i : Side) (y : ℝ) (hy : eIncl (mate i) y) :
    Glued h (.e i 0 y) (.b (G i 0 y).1 (G i 0 y).2)
  | eu (i : Side) (y : ℝ) (hy : eIncl (mate i) y) : Glued h (.e i h y) (.u i 0 y)
  | uf (i : Side) (x : ℝ) (hx : fIncl i x) : Glued h (.f i x 0) (.u i x 0)
  | fl (i : Side) (x : ℝ) (hx : fIncl i x) : Glued h (.f i x h) (.l i x 0)
  | refl (a : Label) : Glued h a a
  | symm {a b : Label} : Glued h a b → Glued h b a
  | trans {a b c : Label} : Glued h a b → Glued h b c → Glued h a c

theorem Glued.eval {a b : Label} {h : ℝ} (g : Glued h a b) {s : Scene} (hs : rigid h s) :
    place s a = place s b := by
  induction g with
  | be i y hy => rw [place,place,(hs i).2.2.2.2.1]; rfl
  | eu i y hy => rw [place,place,(hs i).2.2.2.2.2.1]
  | uf i x hx => rw [place,place,(hs i).2.2.2.2.2.2.1]
  | fl i x hx => rw [place,place,(hs i).2.2.2.2.2.2.2]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

namespace Flat

def normal (h : ℝ) : Label → Prop
  | .e _ d _ | .f _ _ d => 0 < d ∧ d < h
  | _ => True

theorem normalize {h : ℝ} {a : Label} (ha : a ∈ sheet h) :
    ∃ b ∈ sheet h, normal h b ∧ Glued h a b := by
  cases a with
  | b x y | u _ x y | l _ x y => exact ⟨_,ha,trivial,.refl _⟩
  | e i d y =>
    change d ∈ Icc 0 h ∧ eIncl (mate i) y at ha
    have hu : onEdge (edgeE (mate i)) (G i 0 y) :=
      (on_edgeE _ _).mpr ⟨y,ha.2,(swapG i 0 y).symm⟩
    obtain ⟨hb,he⟩ := rim_E (mate i)
    rw [mateMate] at he
    rcases ha.1.1.eq_or_lt with hd|hd
    · subst d
      exact ⟨.b (G i 0 y).1 (G i 0 y).2,Or.inr ⟨_,hb,hu⟩,trivial,.be i y ha.2⟩
    rcases ha.1.2.eq_or_lt with hd'|hd'
    · subst d
      exact ⟨.u i 0 y,Or.inr ⟨_,he,hu⟩,trivial,.eu i y ha.2⟩
    exact ⟨.e i d y,ha,⟨hd,hd'⟩,.refl _⟩
  | f i x d =>
    change fIncl i x ∧ d ∈ Icc 0 h at ha
    have hu : onEdge (edgeF i) (G i x 0) := (on_edgeF _ _).mpr ⟨x,ha.1,rfl⟩
    obtain ⟨hl,he⟩ := rim_F i
    rcases ha.2.1.eq_or_lt with hd|hd
    · subst d
      exact ⟨.u i x 0,Or.inr ⟨_,he,hu⟩,trivial,.uf i x ha.1⟩
    rcases ha.2.2.eq_or_lt with hd'|hd'
    · subst d
      exact ⟨.l i x 0,Or.inr ⟨_,hl,hu⟩,trivial,.fl i x ha.1⟩
    exact ⟨.f i x d,ha,⟨hd,hd'⟩,.refl _⟩

end Flat
end Prism
