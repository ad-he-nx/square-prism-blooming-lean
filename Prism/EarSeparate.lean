module

public import Prism.EarFrontier

/-!
A shelling certificate tests each new triangle against each earlier
triangle. A coordinate line or the line through its base separates
them, with the new apex strictly separated. The only possible contact
is therefore on the closed base.
-/
@[expose] public noncomputable section
namespace Prism.Poly.Ear

open Set Filter Topology

def low (a b c : ℕ) := min (min a b) c
def high (a b c : ℕ) := max (max a b) c

def gap (a b c d e f : ℕ) : Bool :=
  (high d e f ≤ a && high d e f < b && high d e f ≤ c) ||
  (a ≤ low d e f && b < low d e f && c ≤ low d e f)

def separate (t r : Ear) : Bool :=
  gap t.a.1 t.b.1 t.c.1 r.a.1 r.b.1 r.c.1 ||
  gap t.a.2 t.b.2 t.c.2 r.a.2 r.b.2 r.c.2 ||
  (0 ≤ det t.base r.a && 0 ≤ det t.base r.b && 0 ≤ det t.base r.c)

variable {a b c d e f : ℕ} {u v w x y z : ℝ} {t r : Ear}

private theorem mix_below (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+y+z=1) :
    x*val d + y*val e + z*val f ≤ val (high d e f) := by
  let m := high d e f
  have ha : d ≤ m := le_max_of_le_left (le_max_left _ _)
  have hb : e ≤ m := le_max_of_le_left (le_max_right _ _)
  have hc : f ≤ m := le_max_right _ _
  change _ ≤ val m
  linarith only [mul_le_mul_of_nonneg_left (val_mono ha) hx,
    mul_le_mul_of_nonneg_left (val_mono hb) hy,mul_le_mul_of_nonneg_left (val_mono hc) hz,
    congrArg (fun t => t * val m) h]

private theorem mix_above (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+y+z=1) :
    val (low d e f) ≤ x*val d + y*val e + z*val f := by
  let m := low d e f
  have ha : m ≤ d := min_le_of_left_le (min_le_left _ _)
  have hb : m ≤ e := min_le_of_left_le (min_le_right _ _)
  have hc : m ≤ f := min_le_right _ _
  change val m ≤ _
  linarith only [mul_le_mul_of_nonneg_left (val_mono ha) hx,
    mul_le_mul_of_nonneg_left (val_mono hb) hy,mul_le_mul_of_nonneg_left (val_mono hc) hz,
    congrArg (fun t => t * val m) h]

private theorem mix_gap (h : gap a b c d e f = true)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) (hs : u+v+w=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs' : x+y+z=1) :
    u*val a + v*val b + w*val c ≠ x*val d + y*val e + z*val f := by
  simp only [gap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨ha,hb⟩,hc⟩|⟨⟨ha,hb⟩,hc⟩
  · have H : val (high d e f) < u*val a + v*val b + w*val c := by
      linarith only [mul_le_mul_of_nonneg_left (val_mono ha) hu,
        mul_lt_mul_of_pos_left (val_lt hb) hv,mul_le_mul_of_nonneg_left (val_mono hc) hw,
        congrArg (fun t => t * val (high d e f)) hs]
    exact ((mix_below hx hy hz hs').trans_lt H).ne'
  · have H : u*val a + v*val b + w*val c < val (low d e f) := by
      linarith only [mul_le_mul_of_nonneg_left (val_mono ha) hu,
        mul_lt_mul_of_pos_left (val_lt hb) hv,mul_le_mul_of_nonneg_left (val_mono hc) hw,
        congrArg (fun t => t * val (low d e f)) hs]
    exact (H.trans_le (mix_above hx hy hz hs')).ne

theorem separate_contact {q : plane} (ht : t.positive = true)
    (hs : t.separate r = true) (h : q ∈ t.hull) (h' : q ∈ r.hull) : onEdge t.base q := by
  obtain ⟨u,v,w,hu,hv,hw,hh,rfl⟩ := hull_bary h
  rcases hv.eq_or_lt with hv|hv
  · subst v
    exact t.base_mix hu hw hh
  obtain ⟨x,y,z,hx,hy,hz,hh',he⟩ := hull_bary h'
  simp only [separate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases hs with (hs|hs)|⟨⟨ha,hb⟩,hc⟩
  · exact (mix_gap hs hu hv hw hh hx hy hz hh' (congrArg Prod.fst he)).elim
  · exact (mix_gap hs hu hv hw hh hx hy hz hh' (congrArg Prod.snd he)).elim
  · have hpos : 0 < side t.base.swap (t.mix u v w) := by
      rw [mix_base _ hh]
      exact mul_pos hv (area_pos ht)
    rw [he,side_swap,mix_side _ _ hh'] at hpos
    exact (hpos.not_ge (neg_nonpos.mpr (add_nonneg
      (add_nonneg (mul_nonneg hx (det_le ha)) (mul_nonneg hy (det_le hb)))
      (mul_nonneg hz (det_le hc))))).elim

end Prism.Poly.Ear
