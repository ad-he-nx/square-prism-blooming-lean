module

public import Prism.Turns

/-! Two polynomial barriers for the order of the comparison point.
When co ≥ 1/4 its projected position is inside the comparison patch, so
the actual height z cannot vanish there. Elsewhere we can track the
nonwrapping parameter w instead. In the overlap the signs agree. -/

@[expose] public noncomputable section
namespace Prism
open Phase Set

def UpperGood (q r : Turn) (z : ℝ) : Prop :=
  (w q r < 4 ∧ (w q r < 2 ∨ co q r < 1/2)) ∨
  (2 < w q r ∧ w q r < 6 ∧ 1/4 < co q r ∧ 0 < z)

def LowerGood (q r : Turn) (z : ℝ) : Prop :=
  2 < w q r ∨ co q r < 1/2 ∨ z < 0

namespace Phase

def upper (W F z : ℝ) : ℝ :=
  max (min (4-W) (max (2-W) (1/2-F))) (min (W-2) (min (6-W) (min (F-1/4) z)))

def lower (W F z : ℝ) : ℝ :=
  max (W-2) (max (1/2-F) (-z))

theorem upper_pos (q r : Turn) (z : ℝ) :
    0 < upper (w q r) (co q r) z ↔ UpperGood q r z := by
  simp only [upper,UpperGood,lt_max_iff,lt_min_iff,sub_pos]

theorem lower_pos (q r : Turn) (z : ℝ) :
    0 < lower (w q r) (co q r) z ↔ LowerGood q r z := by
  simp only [lower,LowerGood,lt_max_iff,sub_pos,neg_pos]

variable {q r : Turn} {z : ℝ} (hq : q.Valid) (hr : r.Valid)
  (hn : 1/4 ≤ co q r → z ≠ 0)
  (hsg : 1/4 ≤ co q r → co q r ≤ 1/2 → z * si q r < 0)
include hq hr hn hsg

theorem upper_ne : upper (w q r) (co q r) z ≠ 0 := by
  intro e
  have he := e.ge
  simp only [upper,le_max_iff,le_min_iff,sub_nonneg] at he
  suffices hh : UpperGood q r z from e.not_gt ((upper_pos q r z).mpr hh)
  rcases he with ⟨hw,hw'⟩ | ⟨hw,hw',hf,hz⟩
  · have h4 : w q r < 4 := by
      rcases hw.eq_or_lt with h|h
      · have ho := w4 hq hr h
        rcases hw' with h'|h' <;> linarith
      · exact h
    rcases lt_or_ge (w q r) 2 with hw2|hw2
    · exact .inl ⟨h4,.inl hw2⟩
    rcases hw2.eq_or_lt with h|h
    · have h2 := w2 hq hr h.symm
      exact .inl ⟨h4, .inr (by linarith)⟩
    have hc : co q r ≤ 1/2 := hw'.resolve_left h.not_ge
    rcases hc.eq_or_lt with hce|hcl
    · have hnz := hsg (by linarith) hc
      have hp : 0 < z := by
        by_contra! hzn
        exact hnz.not_ge (mul_nonneg_of_nonpos_of_nonpos hzn (mid hq hr h.le h4.le))
      exact .inr ⟨h,by linarith,by linarith,hp⟩
    · exact .inl ⟨h4, .inr hcl⟩
  · have h2 : 2 < w q r := hw.lt_of_ne (by
      intro h; linarith [w2 hq hr h.symm])
    have h6 : w q r < 6 := hw'.lt_of_ne (by
      intro h; linarith [w6 hq hr h])
    have hp : 0 < z := hz.lt_of_ne (Ne.symm (hn hf))
    rcases hf.eq_or_lt with he|hl
    · have h4 : w q r < 4 := by
        by_contra! hnw
        exact (hsg hf (by linarith)).not_ge (mul_nonneg hz (post hq hr hnw hw'))
      exact .inl ⟨h4, .inr (by linarith)⟩
    · exact .inr ⟨h2,h6,hl,hp⟩

theorem lower_ne : lower (w q r) (co q r) z ≠ 0 := by
  intro e
  have he := e.ge
  simp only [lower,le_max_iff,sub_nonneg,neg_nonneg] at he
  suffices hh : LowerGood q r z from e.not_gt ((lower_pos q r z).mpr hh)
  rcases lt_or_ge 2 (w q r) with h|h
  · exact .inl h
  rcases lt_or_ge (co q r) (1/2) with hf|hf
  · exact .inr (.inl hf)
  apply Or.inr
  apply Or.inr
  have h4 : 1/4 ≤ co q r := by linarith
  by_contra! hz
  have hp := hz.lt_of_ne (Ne.symm (hn h4))
  have hl : co q r ≤ 1/2 := by
    rcases he with hw|hc|he'
    · linarith [w2 hq hr (le_antisymm h hw)]
    · exact hc
    · linarith
  exact (hsg h4 hl).not_ge (mul_nonneg hz (low hq hr h))

omit hq hr hn hsg

/-- Upper order is transported forwards and lower order backwards on the
same connected parameter interval. -/
theorem propagate {I : Set ℝ} {a b : ℝ} {q r : ℝ → Turn} {z : ℝ → ℝ}
    (hI : IsPreconnected I) (ha : a ∈ I) (hb : b ∈ I)
    (cq : ContinuousOn q I) (cr : ContinuousOn r I) (cz : ContinuousOn z I)
    (vq : ∀ t ∈ I, (q t).Valid) (vr : ∀ t ∈ I, (r t).Valid)
    (nz : ∀ t ∈ I, 1/4 ≤ co (q t) (r t) → z t ≠ 0)
    (sg : ∀ t ∈ I, 1/4 ≤ co (q t) (r t) → co (q t) (r t) ≤ 1/2 →
      z t * si (q t) (r t) < 0)
    (left : UpperGood (q a) (r a) (z a)) (right : LowerGood (q b) (r b) (z b)) :
    ∀ t ∈ I, UpperGood (q t) (r t) (z t) ∧ LowerGood (q t) (r t) (z t) := by
  have cu : ContinuousOn (fun t => upper (w (q t) (r t)) (co (q t) (r t)) (z t)) I := by
    unfold upper w co Turn.u Turn.c Turn.s; fun_prop
  have cl : ContinuousOn (fun t => lower (w (q t) (r t)) (co (q t) (r t)) (z t)) I := by
    unfold lower w co Turn.u Turn.c Turn.s; fun_prop
  intro t ht
  exact ⟨(upper_pos _ _ _).mp (hI.lt_of_ne cu
      (fun i hi => upper_ne (vq i hi) (vr i hi) (nz i hi) (sg i hi))
      ⟨a,ha,(upper_pos _ _ _).mpr left⟩ ht),
    (lower_pos _ _ _).mp (hI.lt_of_ne cl
      (fun i hi => lower_ne (vq i hi) (vr i hi) (nz i hi) (sg i hi))
      ⟨b,hb,(lower_pos _ _ _).mpr right⟩ ht)⟩

end Phase
end Prism

