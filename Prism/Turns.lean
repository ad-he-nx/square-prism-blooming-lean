module

public import Prism.Joint

/-! Polynomial coordinates for pairs of turns.
The nonwrapping parameter u is increasing, with values 0,...,4
at multiples of a quarter turn. Its sum W need not be additive as
an angle. On W = 2, 4 and 6, the two unit vectors determine each
other, which suffices to locate the half-turns of their product. -/

@[expose] public noncomputable section
namespace Prism.Phase
open Set

def co (q r : Turn) := q.c*r.c - q.s*r.s
def si (q r : Turn) := q.s*r.c + q.c*r.s
def w (q r : Turn) := q.u + r.u
def rev (p : Turn) : Turn := (4-p.u,p.c,-p.s)

variable {q r : Turn} (hq : q.Valid) (hr : r.Valid)

include hq in
theorem cb : -1 ≤ q.c ∧ q.c ≤ 1 := by constructor <;> nlinarith [hq.unit, sq_nonneg q.s]

include hq in
theorem sb : -1 ≤ q.s ∧ q.s ≤ 1 := by constructor <;> nlinarith [hq.unit, sq_nonneg q.c]

include hq in
theorem vrev : (rev q).Valid := by
  constructor
  · change 4-q.u ∈ Icc (0:ℝ) 4
    constructor <;> linarith [hq.hu.1, hq.hu.2]
  · change q.c^2 + (-q.s)^2 = 1
    rw [neg_sq, hq.unit]
  · change 4-q.u ≤ 2 → q.c = 1-(4-q.u) ∧ 0 ≤ -q.s
    intro h
    obtain ⟨hc,hs⟩ := hq.second (by linarith)
    exact ⟨by linarith, by linarith⟩
  · change 2 ≤ 4-q.u → q.c = 4-q.u-3 ∧ -q.s ≤ 0
    intro h
    obtain ⟨hc,hs⟩ := hq.first (by linarith)
    exact ⟨by linarith, by linarith⟩

@[simp] theorem corev (q r : Turn) : co (rev q) (rev r) = co q r := by
  change q.c*r.c - (-q.s)*(-r.s) = _
  rw [neg_mul_neg]; rfl

@[simp] theorem sirev (q r : Turn) : si (rev q) (rev r) = -si q r := by
  change (-q.s)*r.c + q.c*(-r.s) = _
  unfold si; ring

@[simp] theorem wrev (q r : Turn) : w (rev q) (rev r) = 8 - w q r := by
  change 4-q.u + (4-r.u) = _
  unfold w; ring

include hq hr

theorem norm : co q r ^ 2 + si q r ^ 2 = 1 := by
  unfold co si
  linear_combination (r.c^2+r.s^2)*hq.unit + hr.unit

theorem cob : -1 ≤ co q r ∧ co q r ≤ 1 := by
  constructor <;> nlinarith [norm hq hr, sq_nonneg (si q r)]

theorem sib : -1 ≤ si q r ∧ si q r ≤ 1 := by
  constructor <;> nlinarith [norm hq hr, sq_nonneg (co q r)]

theorem w4 (h : w q r = 4) : co q r = 1 := by
  unfold w at h
  have aux (a b : Turn) (va : a.Valid) (vb : b.Valid)
      (ha : a.u ≤ 2) (hb : 2 ≤ b.u) (hw : a.u+b.u=4) : co a b=1 := by
    obtain ⟨ac,as'⟩ := va.first ha
    obtain ⟨bc,bs⟩ := vb.second hb
    have e : a.c=b.c := by linarith
    have f : a.s = -b.s := by
      have u := va.unit
      rw [e] at u
      nlinarith [vb.unit]
    unfold co
    rw [e,f]; nlinarith [vb.unit]
  rcases le_total q.u 2 with hq'|hq'
  · exact aux q r hq hr hq' (by linarith) h
  · have hh := aux r q hr hq (by linarith) hq' (by linarith)
    unfold co at *; linarith

theorem w2 (h : w q r = 2) : co q r = -1 := by
  unfold w at h
  obtain ⟨ac,as'⟩ := hq.first (by linarith [hr.hu.1])
  obtain ⟨bc,bs⟩ := hr.first (by linarith [hq.hu.1])
  have e : q.c= -r.c := by linarith
  have f : q.s = r.s := by
    have u := hq.unit
    rw [e] at u
    nlinarith [hr.unit]
  unfold co
  rw [e,f]; nlinarith [hr.unit]

theorem w6 (h : w q r = 6) : co q r = -1 := by
  rw [← corev q r]
  apply w2 (vrev hq) (vrev hr)
  rw [wrev]; linarith

theorem sip : si q r*(q.s+r.s)=(q.c+r.c)*(1-co q r) := by
  unfold co si
  linear_combination r.c*hq.unit + q.c*hr.unit

theorem siminus : si q r*(q.s-r.s)=(r.c-q.c)*(1+co q r) := by
  unfold co si
  linear_combination r.c*hq.unit - q.c*hr.unit

theorem low (h : w q r ≤ 2) : 0 ≤ si q r := by
  unfold w at h
  obtain ⟨ac,as'⟩ := hq.first (by linarith [hr.hu.1])
  obtain ⟨bc,bs⟩ := hr.first (by linarith [hq.hu.1])
  rcases (add_nonneg as' bs).eq_or_lt with he|he
  · have e : q.s=0 := by linarith
    have f : r.s=0 := by linarith
    simp [si, e, f]
  apply nonneg_of_mul_nonneg_left _ he
  rw [sip hq hr]
  exact mul_nonneg (by linarith) (by linarith [(cob hq hr).2])

private theorem mixed (hu : q.u ≤ 2) (hv : 2 ≤ r.u) (h : w q r ≤ 4) :
    si q r ≤ 0 := by
  unfold w at h
  obtain ⟨ac,as'⟩ := hq.first hu
  obtain ⟨bc,bs⟩ := hr.second hv
  rcases (sub_nonneg.mpr (bs.trans as')).eq_or_lt with he|he
  · have e : q.s=0 := by linarith
    have f : r.s=0 := by linarith
    simp [si, e, f]
  apply nonpos_of_mul_nonpos_left _ he
  rw [siminus hq hr]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(cob hq hr).1])

theorem mid (h : 2 ≤ w q r) (h' : w q r ≤ 4) : si q r ≤ 0 := by
  by_cases hu : 2 ≤ q.u
  · have hv : r.u ≤ 2 := by unfold w at h'; linarith
    have hh := mixed hr hq hv hu (by unfold w at *; linarith)
    unfold si at *; linarith
  by_cases hv : 2 ≤ r.u
  · exact mixed hq hr (le_of_not_ge hu) hv h'
  unfold w at h
  obtain ⟨ac,as'⟩ := hq.first (by linarith)
  obtain ⟨bc,bs⟩ := hr.first (by linarith)
  rcases (add_nonneg as' bs).eq_or_lt with he|he
  · have e : q.s=0 := by linarith
    have f : r.s=0 := by linarith
    simp [si, e, f]
  apply nonpos_of_mul_nonpos_left _ he
  rw [sip hq hr]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(cob hq hr).2])

theorem post (h : 4 ≤ w q r) (h' : w q r ≤ 6) : 0 ≤ si q r := by
  have h0 := mid (vrev hq) (vrev hr) (by rw [wrev]; linarith) (by rw [wrev]; linarith)
  simpa using h0

theorem cszero (hc : co q r = 1 ∨ co q r = -1) : si q r = 0 := by
  rcases hc with h|h <;> have hh := norm hq hr <;> rw [h] at hh <;> nlinarith

end Prism.Phase

