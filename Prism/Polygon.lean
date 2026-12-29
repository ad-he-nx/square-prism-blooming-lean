module

public import Prism.Base

/-!
Directed polygonal boundaries with integer coordinates in a common grid.
A material point belongs to a plate if it is off its boundary and has
winding number one. The winding number uses the positive horizontal ray
and the half-open convention for crossings through a vertex.
-/

@[expose] public noncomputable section
namespace Prism.Poly

abbrev Vertex := ℕ × ℕ
abbrev Segment := Vertex × Vertex
abbrev Polygon := List Vertex
abbrev plane := ℝ × ℝ
abbrev scale : ℕ := 1000000000000000000

def val (k : ℕ) : ℝ := (k : ℝ) / scale

def point (p : Vertex) : plane := (val p.1, val p.2)

def edgeList (p : Polygon) : List Segment := match p with
  | [] => []
  | a :: xs => List.zip (a::xs) (xs ++ [a])

def onEdge (e : Segment) (z : plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ((1-t)*val e.1.1 + t*val e.2.1, (1-t)*val e.1.2 + t*val e.2.2)

def step (a : Vertex) (z : plane) : ℤ := if z.2 < val a.2 then 1 else 0

def side (e : Segment) (z : plane) : ℝ :=
  (val e.1.1-z.1)*(val e.2.2-z.2) - (val e.2.1-z.1)*(val e.1.2-z.2)

def crossing (e : Segment) (z : plane) : ℤ :=
  if 0 < (val e.2.2 - val e.1.2) * side e z then step e.2 z - step e.1 z else 0

def winding (p : Polygon) (z : plane) : ℤ := ((edgeList p).map (fun e => crossing e z)).sum

def inside (p : Polygon) (z : plane) : Prop :=
  (∀ e ∈ edgeList p, ¬ onEdge e z) ∧ winding p z = 1

structure Rect where
  west : ℕ
  east : ℕ
  south : ℕ
  north : ℕ
  deriving Repr

namespace Rect
def holds (r : Rect) (z : plane) : Prop :=
  val r.west < z.1 ∧ z.1 < val r.east ∧ val r.south < z.2 ∧ z.2 < val r.north

def clear (r : Rect) (e : Segment) : Bool :=
  (e.1.1 ≤ r.west && e.2.1 ≤ r.west) ||
  (r.east ≤ e.1.1 && r.east ≤ e.2.1) ||
  (e.1.2 ≤ r.south && e.2.2 ≤ r.south) ||
  (r.north ≤ e.1.2 && r.north ≤ e.2.2)

def atTop (r : Rect) (v : Vertex) : ℤ := if r.north ≤ v.2 then 1 else 0

def count (r : Rect) (e : Segment) : ℤ :=
  if r.east ≤ e.1.1 ∧ r.east ≤ e.2.1 then r.atTop e.2 - r.atTop e.1 else 0

def cert (r : Rect) (p : Polygon) : Bool :=
  (edgeList p).all r.clear && (((edgeList p).map r.count).sum == 1)

def pot (r : Rect) (v : Vertex) (z : plane) : ℤ :=
  if r.east ≤ v.1 then step v z - r.atTop v else 0

end Rect

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b := by
  unfold val
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem side_sign {a b : Vertex} {z : plane}
    (hu : val a.2 ≤ z.2) (hv : z.2 < val b.2) :
    (val a.1 < z.1 → val b.1 < z.1 → side (a,b) z < 0) ∧
    (z.1 < val a.1 → z.1 < val b.1 → 0 < side (a,b) z) := by
  change (_ → _ → (val a.1-z.1)*(val b.2-z.2) - (val b.1-z.1)*(val a.2-z.2) < 0) ∧
         (_ → _ → 0 < (val a.1-z.1)*(val b.2-z.2) - (val b.1-z.1)*(val a.2-z.2))
  constructor
  · intro ua ub
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr ua) (sub_pos.mpr hv)).trans_le
      (mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr ub).le (sub_nonpos.mpr hu)))
  · intro ua ub
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ub).le (sub_nonpos.mpr hu)).trans_lt
      (mul_pos (sub_pos.mpr ua) (sub_pos.mpr hv)))

private theorem cross_u {a b : Vertex} {z : plane}
    (hu : val a.2 ≤ z.2) (hv : z.2 < val b.2) :
    (val a.1 < z.1 → val b.1 < z.1 → crossing (a,b) z = 0) ∧
    (z.1 < val a.1 → z.1 < val b.1 → crossing (a,b) z = step b z - step a z) := by
  have hp := sub_pos.mpr (hu.trans_lt hv)
  constructor
  · intro ha hb
    exact ite_eq_right (not_lt.mpr (mul_neg_of_pos_of_neg hp ((side_sign hu hv).1 ha hb)).le)
  · intro ha hb
    exact ite_eq_left (mul_pos hp ((side_sign hu hv).2 ha hb))

private theorem cross_rev (a b : Vertex) (z : plane) :
    crossing (a,b) z = -crossing (b,a) z := by
  have he : (val b.2 - val a.2)*side (a,b) z = (val a.2 - val b.2)*side (b,a) z := by
    simp only [side]
    ring
  simp only [crossing, he]
  split <;> ring

private theorem cross_lr (a b : Vertex) (z : plane) :
    (val a.1 < z.1 → val b.1 < z.1 → crossing (a,b) z = 0) ∧
    (z.1 < val a.1 → z.1 < val b.1 → crossing (a,b) z = step b z - step a z) := by
  by_cases ha : z.2 < val a.2 <;> by_cases hb : z.2 < val b.2
  · simp [crossing, step, ha, hb]
  · have ⟨hl,hr⟩ := cross_u (le_of_not_gt hb) ha
    rw [cross_rev]
    exact ⟨fun h k => by rw [hl k h, neg_zero], fun h k => by rw [hr k h, neg_sub]⟩
  · exact cross_u (le_of_not_gt ha) hb
  · simp [crossing, step, ha, hb]


private theorem separate {r : Rect} {z : plane} {e : Segment} (hz : r.holds z)
    (hc : r.clear e = true) :
    ¬onEdge e z ∧ crossing e z = r.count e + (r.pot e.2 z - r.pot e.1 z) := by
  obtain ⟨a,b⟩ := e
  have ⟨hw,he,hs,hn⟩ := hz
  simp only [Rect.clear, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)|⟨ha,hb⟩)
  · have h1 := (val_mono ha).trans_lt hw
    have h2 := (val_mono hb).trans_lt hw
    constructor
    · rintro ⟨t,ht,ht',htz⟩
      have := congrArg Prod.fst htz
      simp only [] at this
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul] at this; linarith
      · linarith only [this, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht'),
          mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht (Ne.symm ht0))]
    · have hne1 : ¬r.east ≤ a.1 := fun h => ((he.trans_le (val_mono h)).not_ge h1.le)
      have hne2 : ¬r.east ≤ b.1 := fun h => ((he.trans_le (val_mono h)).not_ge h2.le)
      rw [(cross_lr a b z).1 h1 h2]
      simp [Rect.count, Rect.pot, hne1, hne2]
  · have h1 := he.trans_le (val_mono ha)
    have h2 := he.trans_le (val_mono hb)
    constructor
    · rintro ⟨t,ht,ht',htz⟩
      have := congrArg Prod.fst htz
      simp only [] at this
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul] at this; linarith
      · linarith only [this, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht'),
          mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht (Ne.symm ht0))]
    · rw [(cross_lr a b z).2 h1 h2]
      simp only [Rect.count, Rect.pot, ha, hb, and_self, ite_true]
      ring
  · have h1 := (val_mono ha).trans_lt hs
    have h2 := (val_mono hb).trans_lt hs
    constructor
    · rintro ⟨t,ht,ht',htz⟩
      have := congrArg Prod.snd htz
      simp only [] at this
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul] at this; linarith
      · linarith only [this, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht'),
          mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht (Ne.symm ht0))]
    · have hne1 : ¬r.north ≤ a.2 := fun h => ((hn.trans_le (val_mono h)).not_ge h1.le)
      have hne2 : ¬r.north ≤ b.2 := fun h => ((hn.trans_le (val_mono h)).not_ge h2.le)
      simp [Rect.count, Rect.pot, Rect.atTop, crossing, step, h1.not_gt, h2.not_gt, hne1, hne2]
  · have h1 := hn.trans_le (val_mono ha)
    have h2 := hn.trans_le (val_mono hb)
    constructor
    · rintro ⟨t,ht,ht',htz⟩
      have := congrArg Prod.snd htz
      simp only [] at this
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul] at this; linarith
      · linarith only [this, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr ht'),
          mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne ht (Ne.symm ht0))]
    · simp [Rect.count, Rect.pot, Rect.atTop, crossing, step, h1, h2, ha, hb]

private theorem telescopes (f : Vertex → ℤ) (a b : Vertex) (xs : List Vertex) :
    ((List.zip (a::xs) (xs ++ [b])).map (fun e => f e.2 - f e.1)).sum = f b - f a := by
  induction xs generalizing a with
  | nil => simp
  | cons c xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem Rect.inspect {r : Rect} {p : Polygon} (hc : (edgeList p).all r.clear = true)
    {z : plane} (hz : r.holds z) :
    (∀ e ∈ edgeList p, ¬ onEdge e z) ∧ winding p z = ((edgeList p).map r.count).sum := by
  simp only [List.all_eq_true] at hc
  have hp := fun e he => separate hz (hc e he)
  refine ⟨fun e he => (hp e he).1, ?_⟩
  have hh : winding p z =
      ((edgeList p).map (fun e => r.count e + (r.pot e.2 z - r.pot e.1 z))).sum := by
    exact congrArg List.sum (List.map_congr_left (fun e he => (hp e he).2))
  rw [hh, List.sum_map_add]
  cases p with
  | nil => simp [edgeList]
  | cons a xs =>
    have h := telescopes (fun v => r.pot v z) a a xs
    unfold edgeList
    rw [h, sub_self, add_zero]

theorem Rect.subset_inside {r : Rect} {p : Polygon} (hc : r.cert p = true)
    {z : plane} (hz : r.holds z) : inside p z := by
  simp only [Rect.cert, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hb,hw⟩ := Rect.inspect hc.1 hz
  exact ⟨hb,hw.trans hc.2⟩

def Rect.outside (r : Rect) (p : Polygon) : Bool :=
  (edgeList p).all r.clear && (((edgeList p).map r.count).sum == 0)

theorem Rect.excludes {r : Rect} {p : Polygon} (hc : r.outside p = true)
    {z : plane} (hz : r.holds z) : ¬ inside p z := by
  simp only [Rect.outside, Bool.and_eq_true, beq_iff_eq] at hc
  have hw := (Rect.inspect hc.1 hz).2.trans hc.2
  exact fun hi => zero_ne_one (hw.symm.trans hi.2)

theorem side_of_box (e : Segment) (z : plane) :
    (val e.1.1 < z.1 → val e.2.1 < z.1 → crossing e z = 0) ∧
    (z.1 < val e.1.1 → z.1 < val e.2.1 → crossing e z = step e.2 z - step e.1 z) :=
  cross_lr e.1 e.2 z

theorem boundary_sum (p : Polygon) (f : Vertex → ℤ) :
    ((edgeList p).map (fun e => f e.2 - f e.1)).sum = 0 := by
  cases p with
  | nil => simp [edgeList]
  | cons a xs =>
    exact (telescopes f a a xs).trans (sub_self _)

end Prism.Poly
