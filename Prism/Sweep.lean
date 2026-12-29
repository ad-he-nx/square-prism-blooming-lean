module

public import Prism.Cuts

/-! A signed crossing certificate for all material points simultaneously.
On each half-open horizontal band, active edges are paired left to right.
Every downward crossing has an upward partner weakly to its right.
Sorting is only a way to find the pairs. The certificate checks the order. -/
@[expose] public noncomputable section
namespace Prism.Poly

def score (es : List Segment) (z : plane) : ℤ :=
  (es.map (fun e => crossing e z)).sum

namespace Sweep

def active (a b : ℕ) (e : Segment) : Bool :=
  !(e.1.2 == e.2.2 || (e.1.2 ≤ a && e.2.2 ≤ a) || (b ≤ e.1.2 && b ≤ e.2.2))

def matched (a b : ℕ) (e f : Segment) : Bool :=
  b ≤ e.1.2 && e.2.2 ≤ a && f.1.2 ≤ a && b ≤ f.2.2 &&
  e.1.1 ≤ f.1.1 && e.1.1 ≤ f.2.1 && e.2.1 ≤ f.1.1 && e.2.1 ≤ f.2.1

def row (a b : ℕ) : List Segment → Bool
  | [] => true
  | [_] => false
  | e::f::es => matched a b e f && row a b es

def bands (es : List Segment) (a : ℕ) : List ℕ → Bool
  | [] => a == scale
  | b::bs => (a == b || row a b (es.filter (active a b))) && bands es b bs

def leX (e f : Segment) : Bool := e.1.1 + e.2.1 ≤ f.1.1 + f.2.1

def cert (p : Polygon) : Bool :=
  bands ((edgeList p).insertionSort (fun e f => leX e f = true)) 0 ((p.map Prod.snd).insertionSort (· ≤ ·) ++ [scale])

variable {a b : ℕ} {e f : Segment} {z : plane}

private theorem inactive_zero (ha : val a ≤ z.2) (hb : z.2 < val b)
    (hi : active a b e = false) : crossing e z = 0 := by
  simp only [active,Bool.not_eq_false',Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at hi
  rcases hi with (h|⟨h,k⟩)|⟨h,k⟩
  · simp [crossing,h]
  · have h₁ := (val_mono h).trans ha
    have h₂ := (val_mono k).trans ha
    simp [crossing,step,h₁.not_gt,h₂.not_gt]
  · have h₁ := hb.trans_le (val_mono h)
    have h₂ := hb.trans_le (val_mono k)
    simp [crossing,step,h₁,h₂]

private theorem filter_score (ha : val a ≤ z.2) (hb : z.2 < val b)
    (es : List Segment) : score (es.filter (active a b)) z = score es z := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : active a b e
    · rw [List.filter_cons_of_neg (by simp [h]),ih]
      simp [score,inactive_zero ha hb h]
    · rw [List.filter_cons_of_pos h]
      simp only [score,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]

private theorem pair_nonneg (ha : val a ≤ z.2) (hb : z.2 < val b)
    (hm : matched a b e f = true) : 0 ≤ crossing e z + crossing f z := by
  simp only [matched,Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨e₁,e₂⟩,f₁⟩,f₂⟩,h₁₁⟩,h₁₂⟩,h₂₁⟩,h₂₂⟩ := hm
  have E := hb.trans_le (val_mono e₁)
  have E' := (val_mono e₂).trans ha
  have F := (val_mono f₁).trans ha
  have F' := hb.trans_le (val_mono f₂)
  by_cases hx : val e.1.1 ≤ z.1 ∧ val e.2.1 ≤ z.1
  · have hs : 0 ≤ side e z := sub_nonneg.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sub_nonneg.mpr E.le)).trans
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) (sub_nonpos.mpr E')))
    have hsg : (val e.2.2 - val e.1.2)*side e z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (E'.trans E.le)) hs
    simp [crossing, hsg.not_gt, step, F.not_gt, F']
    split <;> norm_num
  · have hfg : z.1 < val f.1.1 ∧ z.1 < val f.2.1 := by
      by_cases hw : val e.1.1 ≤ z.1
      · have hk := lt_of_not_ge (fun h => hx ⟨hw,h⟩)
        exact ⟨hk.trans_le (val_mono h₂₁),hk.trans_le (val_mono h₂₂)⟩
      · have hk := lt_of_not_ge hw
        exact ⟨hk.trans_le (val_mono h₁₁),hk.trans_le (val_mono h₁₂)⟩
    have hsg : 0 < (val f.2.2 - val f.1.2)*side f z := by
      refine mul_pos (sub_pos.mpr (F.trans_lt F')) ?_
      exact sub_pos.mpr
        ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfg.2.le) (sub_nonpos.mpr F)).trans_lt
          (mul_pos (sub_pos.mpr hfg.1) (sub_pos.mpr F')))
    simp [crossing,hsg,step,E,E'.not_gt,F.not_gt,F']
    split <;> norm_num

private theorem row_nonneg (ha : val a ≤ z.2) (hb : z.2 < val b) :
    ∀ es : List Segment, row a b es = true → 0 ≤ score es z
  | [],_ => by simp [score]
  | [_],hw => by simp [row] at hw
  | e::f::es,hw => by
    simp only [row,Bool.and_eq_true] at hw
    have h := add_nonneg (pair_nonneg ha hb hw.1) (row_nonneg ha hb es hw.2)
    simpa only [score,List.map_cons,List.sum_cons,add_assoc] using h

private theorem bands_nonneg {es : List Segment} (hz : z.2 < 1)
    (hs : List ℕ) (ha : val a ≤ z.2) (hc : bands es a hs = true) :
    0 ≤ score es z := by
  induction hs generalizing a with
  | nil =>
    simp only [bands,beq_iff_eq] at hc
    rw [hc,show val scale = 1 by norm_num [val,scale]] at ha
    exact (hz.not_ge ha).elim
  | cons b hs ih =>
    simp only [bands,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    by_cases h : z.2 < val b
    · rcases hc.1 with h'|h'
      · rw [h'] at ha; exact (h.not_ge ha).elim
      · rw [← filter_score ha h es]
        exact row_nonneg ha h _ h'
    · exact ih (le_of_not_gt h) hc.2

theorem winding_nonneg {p : Polygon} (hc : cert p = true)
    (hz : square z) : 0 ≤ winding p z := by
  have h₀ : val 0 ≤ z.2 := by rw [show val 0 = 0 by norm_num [val]]; exact hz.2.2.1.le
  have h := bands_nonneg hz.2.2.2 _ h₀ hc
  exact h.trans_eq (((List.perm_insertionSort (fun e f => leX e f = true) (edgeList p)).map (fun e => crossing e z)).sum_eq)

end Sweep
end Prism.Poly
