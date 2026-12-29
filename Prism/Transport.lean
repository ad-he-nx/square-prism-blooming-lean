module

public import Prism.Mark

/-! Initial and terminal signs for the two barriers and transport along
a continuous path. -/

@[expose] public noncomputable section
namespace Prism
open Set Phase

namespace Phase
open AngleTest

theorem small_u : cut < 1 / 100 := by unfold cut; linarith [cLo]

/-- At the threshold the point lies strictly above the partner plate if the
sine of the second turn is sufficiently small or negative. -/
theorem threshold {p q r : Step} (hp : p.OK eps) (hq : q.OK eps)
    (hr : r.OK eps) (hu : p.t.u = cut) (hv : r.t.u ≤ cut) (hs : q.t.s ≤ 20*S) :
    0 < mark p q r := by
  have hp0 : 0 ≤ p.c := by
    have := (abs_le.mp (approx_trig hp hu.le).1).1
    linarith
  have hl : 0.99 < r.c := by
    have := (abs_le.mp (approx_trig hr hv).1).1
    linarith
  have hz : 0.0000003 < vz p q r := by
    have e : q.s*y₀+q.z ≤ (20*S+eps)*y₀+eps := by
      have b := (abs_le.mp hq.hs).2
      have c := (abs_le.mp hq.hz).2
      have d : q.s ≤ 20*S+eps := by linarith only [hs,b]
      exact add_le_add (mul_le_mul_of_nonneg_right d (by norm_num [y₀,mu])) c
    have a := (mul_le_mul_of_nonneg_left e hp0).trans
      (mul_le_of_le_one_left (by unfold S eps y₀ mu; positivity) (abs_le.mp (unit_c hp)).2)
    have u := (atTurn hp.valid hu).2
    have lh := (abs_le.mp hp.hs).1
    have lz := (abs_le.mp hp.hz).1
    have uz := (abs_le.mp hr.hz).2
    change 0.0000003 < p.s*x₀ - p.c*(q.s*y₀+q.z) + p.z - r.z
    unfold eps S x₀ y₀ mu at *
    linarith only [a,u,lh,lz,uz]
  have hy : |vy p q r| ≤ 0.01 := by
    have a := quickY (p:=p) hq hr
    have b := (ybound hq.valid).1
    rw [show vy p q r = (vy p q r-q.t.c*y₀)+q.t.c*y₀ by ring]
    exact (abs_add_le _ _).trans ((add_le_add a b).trans (by norm_num))
  have a := (abs_le.mp (prod_bound (approx_trig hr hv).2 hy)).2
  have b := mul_lt_mul_of_pos_left hz (show 0 < r.c by linarith)
  change 0 < r.c*vz p q r - r.s*vy p q r
  linarith only [hl,a,b]

theorem near_cos {q r : Turn} (hq : q.Valid) (hr : r.Valid) (hv : r.u ≤ cut)
    (hc : 0.99 < q.c) : 1/2 < co q r := by
  obtain ⟨hl,_,h0,h1⟩ := smallTurn hr hv
  have a : 0.999 < r.c := cLo.trans_le hl
  have b := mul_lt_mul_of_pos_right hc (show 0 < r.c by linarith)
  have e := mul_le_mul_of_nonneg_right (sb hq).2 h0
  unfold co
  unfold S at h1
  linarith

theorem left {p q r : Step} (hp : p.OK eps) (hq : q.OK eps) (hr : r.OK eps)
    (hleft : (q.t.u = 0 ∧ r.t.u = 0) ∨ (p.t.u = cut ∧ r.t.u ≤ cut)) :
    UpperGood q.t r.t (mark p q r) := by
  rcases hleft with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨by unfold w; linarith, .inl (by unfold w; linarith)⟩
  have rv := hb.trans_lt small_u
  have wc : w q.t r.t < 6 := by unfold w; linarith [hq.valid.hu.2]
  rcases lt_or_ge (w q.t r.t) 2 with e|e
  · exact .inl ⟨by linarith, .inl e⟩
  rcases lt_or_ge (co q.t r.t) (1/2) with hf|hf
  · have hh : w q.t r.t < 4 := by
      by_contra! h
      unfold w at h
      have hy := (hq.valid.second (by linarith)).1
      exact hf.not_ge (near_cos hq.valid hr.valid hb (by linarith)).le
    exact .inl ⟨hh,.inr hf⟩
  have w2' : 2 < w q.t r.t := e.lt_of_ne (by
    intro he; linarith [w2 hq.valid hr.valid he.symm])
  refine .inr ⟨w2',wc,by linarith,threshold hp hq hr ha hb ?_⟩
  have gt : 2 ≤ q.t.u := by
    by_contra! h
    obtain ⟨a,b⟩ := hq.valid.first h.le
    obtain ⟨rl,_,rs,_⟩ := smallTurn hr.valid hb
    unfold w at e
    unfold co at hf
    have ac : q.t.c ≤ 0 := by linarith
    have rc : 0 ≤ r.t.c := by linarith [cLo]
    linarith only [hf,mul_nonpos_of_nonpos_of_nonneg ac rc,mul_nonneg b rs]
  exact (hq.valid.second gt).2.trans (by norm_num [S])

theorem right {q r : Turn} (hq : q.Valid) (hr : r.Valid) (hv : 0.99 ≤ r.u)
    (z : ℝ) : LowerGood q r z := by
  rcases lt_or_ge 2 (w q r) with e|e
  · exact .inl e
  apply Or.inr
  apply Or.inl
  unfold w at e
  obtain ⟨a,b⟩ := hq.first (by linarith)
  obtain ⟨c,d⟩ := hr.first (by linarith [hq.hu.1])
  have m := mul_nonneg b d
  unfold co
  rcases le_total 0 q.c with h|h
  · have av := mul_le_mul_of_nonneg_left (show r.c ≤ 0.01 by linarith) h
    linarith [(cb hq).2]
  · have av := mul_le_mul_of_nonpos_left (cb hr).1 h
    linarith

end Phase

/-- At the start of the remote comparison interval, if the active constraint
is the first opening angle, the sine along the second strip exceeds 20S. -/
theorem phase_start {p q r : Step} (pOK : p.OK 0.00000000000001) (qOK : q.OK 0.00000000000001)
    (rOK : r.OK 0.00000000000001) (hcut : p.t.u = cut) (hr : r.t.u ≤ cut)
    (hq : q.t.u ≤ 1) (hg : LowerGood q.t r.t (mark p q r)) : 20*S ≤ q.t.s := by
  by_contra! h
  have h1 := (AngleTest.nearTurn qOK.valid hq (h.le.trans (by norm_num [S]))).1
  have h2 := near_cos qOK.valid rOK.valid hr h1
  have h3 := threshold pOK qOK rOK hcut hr h.le
  rcases hg with hw|hf|hz
  · unfold w at hw; linarith [small_u]
  · exact hf.not_ge h2.le
  · exact hz.not_ge h3.le

theorem phase_on {I : Set ℝ} {a b : ℝ} {p q r : ℝ → Step}
    (hI : IsPreconnected I) (ha : a ∈ I) (hb : b ∈ I)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) (hr : ContinuousOn r I)
    (okp : ∀ t ∈ I, (p t).OK 0.00000000000001)
    (okq : ∀ t ∈ I, (q t).OK 0.00000000000001)
    (okr : ∀ t ∈ I, (r t).OK 0.00000000000001)
    (hcut : ∀ t ∈ I, (p t).t.u ≤ cut)
    (hleft : ((q a).t.u=0 ∧ (r a).t.u=0) ∨ ((p a).t.u=cut ∧ (r a).t.u≤cut))
    (hright : 0.99 ≤ (r b).t.u)
    (hn : ∀ t ∈ I, 1/4 ≤ (q t).t.c*(r t).t.c - (q t).t.s*(r t).t.s →
      mark (p t) (q t) (r t) ≠ 0) :
    ∀ t ∈ I, UpperGood (q t).t (r t).t (mark (p t) (q t) (r t)) ∧
             LowerGood (q t).t (r t).t (mark (p t) (q t) (r t)) := by
  have cz : ContinuousOn (fun t => mark (p t) (q t) (r t)) I := by
    unfold mark height Pt.Y Pt.Z lo Step.c Step.s Step.x Step.z; fun_prop
  exact propagate hI ha hb hq.fst hr.fst cz (fun t h => (okq t h).valid)
    (fun t h => (okr t h).valid) hn
    (fun t h => band_sign (okp t h) (okq t h) (okr t h) (hcut t h))
    (Phase.left (okp a ha) (okq a ha) (okr a ha) hleft)
    (Phase.right (okq b hb).valid (okr b hb).valid hright _)
end Prism
