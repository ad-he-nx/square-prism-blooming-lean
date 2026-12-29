module

public import Prism.RemoteBox

/-! Continuity and separation for the remote comparison. -/
@[expose] public noncomputable section
namespace Prism
open Set Filter Topology AngleTest Remote

namespace Remote

variable {ι : Type} {l : Filter ι} {p q v : ι → Step} {P Q V : Turn}

theorem eventualWindow (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hv : Tendsto v l (𝓝 (pureStep V))) (hpc : P.c = C) (hps : P.s = S)
    (hqv : Q.Valid) (hvv : V.Valid) (hvu : V.u ≤ cut) (hqu : Q.u ≤ 1) (hqs : Q.s ≤ 1/10) :
    ∀ᶠ n in l, Window (p n) (q n) (v n) := by
  obtain ⟨pc,ps,px,_⟩ := stepLimits hp
  obtain ⟨qc,qs,qx,qz⟩ := stepLimits hq
  obtain ⟨vc,_,vx,_⟩ := stepLimits hv
  obtain ⟨vc0,vc1,_,_⟩ := smallTurn hvv hvu
  obtain ⟨qc0,qc1,qs0⟩ := nearTurn hqv hqu hqs
  have bpc : |P.c-1| < 0.001 := by
    rw [hpc,abs_lt]
    constructor <;> linarith [cLo,cHi]
  have bps : |P.s| < 0.001 := by rw [hps]; norm_num [S]
  have bqc : |Q.c-1| < 0.02 := by rw [abs_lt];constructor <;> linarith
  have bqs : |Q.s| < 0.11 := by rw [abs_lt];constructor <;> linarith
  have bvc : |V.c-1| < 2*S^2 := by
    have := cosBounds.1
    rw [abs_lt]
    unfold S at this ⊢
    constructor <;> linarith
  filter_upwards [((pc.sub_const 1).abs).eventually_lt_const bpc,
    ps.abs.eventually_lt_const bps, px.abs.eventually_lt_const (show |(0:ℝ)| < 0.001 by norm_num),
    ((qc.sub_const 1).abs).eventually_lt_const bqc, qs.abs.eventually_lt_const bqs,
    qx.abs.eventually_lt_const (show |(0:ℝ)| < S^2 by norm_num [S]),
    qz.abs.eventually_lt_const (show |(0:ℝ)| < 0.001 by norm_num),
    ((vc.sub_const 1).abs).eventually_lt_const bvc,
    vx.abs.eventually_lt_const (show |(0:ℝ)| < S^2/10 by norm_num [S])]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem limitHeight (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hv : Tendsto v l (𝓝 (pureStep V))) (a : Bool) (x y : ℝ) :
    Tendsto (fun n => remoteHeight a (p n) (q n) (v n) x y) l
      (𝓝 (remoteHeight a (pureStep P) (pureStep Q) (pureStep V) x y)) := by
  obtain ⟨pc,ps,px,pz⟩ := stepLimits hp
  obtain ⟨qc,qs,qx,qz⟩ := stepLimits hq
  obtain ⟨vc,vs,vx,vz⟩ := stepLimits hv
  have dx := ((pc.mul_const x).add (ps.mul ((qs.mul_const y).add qz))).add px
  have dy := (qc.mul_const y).add qx
  have dz := ((ps.mul_const x).sub (pc.mul ((qs.mul_const y).add qz))).add pz
  cases a
  · exact (vc.mul (dz.sub vz)).sub (vs.mul ((dx.const_sub 1).sub vx))
  · exact (vc.mul (dz.sub vz)).sub (vs.mul ((dy.const_sub 1).sub vx))

theorem signLeft {t T : ℝ} {f : ℝ → ℝ} (ht : t ≤ T) (hc : ContinuousOn f (Icc t T))
    (hn : ∀ s ∈ Icc t T, f s ≠ 0) (hh : 0 < f T) : 0 < f t := by
  by_contra! h
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht hc (show 0 ∈ Icc (f t) (f T) from ⟨h,hh.le⟩)
  exact hn s hs eq

theorem signRight {t T : ℝ} {f : ℝ → ℝ} (ht : t ≤ T) (hc : ContinuousOn f (Icc t T))
    (hn : ∀ s ∈ Icc t T, f s ≠ 0) (hh : f t < 0) : f T < 0 := by
  by_contra! h
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht hc (show 0 ∈ Icc (f t) (f T) from ⟨hh.le,h⟩)
  exact hn s hs eq

theorem endToMark {p q r v : Step} {D : Tiles} {i : Side} {a : Bool}
    (hd : Patches D) (hs : Safe D i a p q r v) (hw : Window p q v)
    (he : 0 < remoteHeight a p q v (endX a) (10*S^2)) :
    0 < remoteMark a p q v := by
  have ix : startX a ≤ endX a := by cases a <;> norm_num [startX,endX]
  have iy : 10*S^2 ≤ 0.02 := by norm_num [S]
  have hx : 0 < remoteHeight a p q v (startX a) (10*S^2) := by
    apply signLeft (f := fun t => remoteHeight a p q v t (10*S^2)) ix _ _ he
    · cases a <;> simp only [remoteHeight, Pt.X, Pt.Y, Pt.Z, lo, Bool.false_eq_true, ite_false,
        ite_true] <;> fun_prop
    · intro t h
      exact hw.nonzero hd hs ⟨h.1,h.2,le_rfl,iy⟩
  have hneg : -remoteHeight a p q v (startX a) 0.02 < 0 := by
    apply signRight (f := fun t => -remoteHeight a p q v (startX a) t) iy _ _ (neg_neg_of_pos hx)
    · cases a <;> simp only [remoteHeight, Pt.X, Pt.Y, Pt.Z, lo, Bool.false_eq_true, ite_false,
        ite_true] <;> fun_prop
    · intro t h
      exact neg_ne_zero.mpr (hw.nonzero hd hs ⟨le_rfl,ix,h.1,h.2⟩)
  exact neg_neg_iff_pos.mp hneg
end Remote

/-- At the fixed material point over the far inspection patch, the sign
persists for arbitrary motion as long as the three angles stay small. -/
theorem remote_path {D : Tiles} {i : Side} {a : Bool} {p q r v : ℝ → Step} {t0 T : ℝ}
    (hd : Patches D) (ht : t0 ≤ T)
    (hp : ContinuousOn p (Icc t0 T)) (hq : ContinuousOn q (Icc t0 T)) (hv : ContinuousOn v (Icc t0 T))
    (hs : ∀ t ∈ Icc t0 T, Safe D i a (p t) (q t) (r t) (v t))
    (ho : ∀ t ∈ Icc t0 T, (p t).OK (1/10^14) ∧ (q t).OK (1/10^14) ∧ (v t).OK (1/10^14))
    (hb : ∀ t ∈ Icc t0 T, (p t).t.u ≤ cut ∧ (v t).t.u ≤ cut ∧ (q t).t.u ≤ 1 ∧ (q t).t.s ≤ 1/10)
    (hs0 : remoteMark a (p t0) (q t0) (v t0) < 0) : remoteMark a (p T) (q T) (v T) < 0 := by
  apply signRight (f := fun t => remoteMark a (p t) (q t) (v t)) ht _ _ hs0
  · cases a <;> simp only [remoteMark, remoteHeight, Pt.X, Pt.Y, Pt.Z, lo, Step.c, Step.s,
      Step.x, Step.z, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  · intro t h
    obtain ⟨po,qo,vo⟩ := ho t h
    obtain ⟨pu,vu,qu,qs⟩ := hb t h
    exact (windowOfOK po qo vo pu vu qu qs).nonzero hd (hs t h)
      ⟨le_rfl,by cases a <;> norm_num [startX,endX],by norm_num [S],le_rfl⟩
end Prism
