module

public import Prism.Passage

/-! The limiting directions with a zero cosine. -/
@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

variable {ι : Type} {l : Filter ι} [l.NeBot] {p q r v : ι → Step}
    {P Q R : Turn} {D : Tiles} {i : Side} {a : Bool} {X Y : ℝ}

theorem dualBox (hp : UnitStep (pureStep P)) (hq : UnitStep (pureStep Q))
    (hr : UnitStep (pureStep R)) (ht : Target X Y)
    (hz : height (pureStep R) (lo (pureStep P) (pureStep Q) X Y) = 0) :
    let T := lo (pureStep P) (pureStep Q) X Y
    inboxL (pureStep P) (pureStep Q) (sideUp (pureStep R) T.X (across (pureStep R) T)) := by
  dsimp only
  rw [← upperInv hr hz]
  generalize pureStep P = u at *
  generalize pureStep Q = w at *
  unfold UnitStep at hp hq
  have hd : dz u w (lo u w X Y) = w.s*Y := by
    simp only [dz,lo,Pt.X,Pt.Z]
    linear_combination (w.s*Y+w.z)*hp
  have he : dx u (lo u w X Y) = X := by
    simp only [dx,lo,Pt.X,Pt.Z]
    linear_combination X*hp
  have hf : dy u w (lo u w X Y) = Y := by
    unfold dy; rw [hd]; simp only [lo,Pt.Y]
    linear_combination Y*hq
  unfold inboxL; rw [he,hf]; exact target_in ht

theorem turnBound {T : Turn} (h : T.Valid) : -1 ≤ T.s ∧ T.s ≤ 1 := by
  constructor <;> nlinarith [h.unit,sq_nonneg T.c]

variable (s : Setting D i a l p q r v P Q R)
include s

theorem fCross (rc : R.c = 0) (rs : R.s = 1) (qc : Q.c < 0) : False := by
  let y : ℝ := 0.00000001
  have ht : Target F y := by norm_num [Target,F,y]
  have he : inboxU (pureStep R) (lo (pureStep P) (pureStep Q) F y) := by
    have hc := mul_le_mul_of_nonneg_left (turnBound s.vq).2 (show 0 ≤ C by linarith [cLo])
    have hd := mul_le_mul_of_nonneg_left (turnBound s.vq).1 (show 0 ≤ C by linarith [cLo])
    have H := turnBound s.vq
    simp only [inboxU,InBox,across,lo,Pt.X,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,
      pureStep,rc,rs,s.pc,s.ps,F,y,S]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [H.1,H.2,cLo,cHi]
  have hz : 0 < height (pureStep R) (lo (pureStep P) (pureStep Q) F y) := by
    simp only [height,lo,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,pureStep,rc,rs,y]
    linarith
  obtain ⟨n,hn,hn'⟩ := ((passF s rc rs ht he).and
    ((zLim s.hr (loLim s.hp s.hq F tendsto_const_nhds)).eventually_const_lt hz)).exists
  exact (not_lt_of_ge hn.le) hn'

theorem eCross (qc : Q.c = 0) (qs : Q.s = 1) (rc : R.c < 0) : False := by
  let y : ℝ := 0.00000001
  have ht : Target F y := by norm_num [Target,F,y]
  have he : inboxL (pureStep P) (pureStep Q) (sideUp (pureStep R) F y) := by
    have hc := mul_le_mul_of_nonneg_left (turnBound s.vr).2 (show 0 ≤ C by linarith [cLo])
    have hd := mul_le_mul_of_nonneg_left (turnBound s.vr).1 (show 0 ≤ C by linarith [cLo])
    have H := turnBound s.vr
    simp only [inboxL,InBox,dx,dy,dz,sideUp,Pt.X,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,
      pureStep,qc,qs,s.pc,s.ps,F,y,S]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [H.1,H.2,cLo,cHi]
  have hz : 0 < dh (pureStep P) (pureStep Q) (sideUp (pureStep R) F y) := by
    simp only [dh,sideUp,Pt.Y,Step.c,Step.s,Step.x,Step.z,pureStep,qc,qs,y]
    linarith
  obtain ⟨n,hn,hn'⟩ := ((passE s qc qs tendsto_const_nhds tendsto_const_nhds ht he).and
    ((dLim s.hp s.hq (sideLim s.hr tendsto_const_nhds tendsto_const_nhds)).eventually_const_lt hz)).exists
  exact (not_lt_of_ge hn.le) hn'

omit [l.NeBot] in
theorem positiveProduct (qc : Q.c = 0) (qs : Q.s = 1) (rc : R.c = 0)
    (ht : Target X Y)
    (hT : let T := lo (pureStep P) (pureStep Q) X Y
          Target T.X (across (pureStep R) T)) :
    ∀ᶠ n in l, 0 < height (r n) (lo (p n) (q n) X Y) * normal (p n) (q n) (r n) := by
  have hu : UnitStep (pureStep P) := by
    change P.c^2+P.s^2=1; rw [s.pc,s.ps]; exact csq
  have hz : height (pureStep R) (lo (pureStep P) (pureStep Q) X Y) = 0 := by
    simp [height,Pt.Y,lo,pureStep,Step.c,Step.x,qc,rc]
  have hL := dualBox hu (show UnitStep (pureStep Q) from s.vq.unit)
    (show UnitStep (pureStep R) from s.vr.unit) ht hz
  have hl := loLim s.hp s.hq X (tendsto_const_nhds (x := Y))
  have hx : Tendsto (fun n => (lo (p n) (q n) X Y).X) l
      (𝓝 (lo (pureStep P) (pureStep Q) X Y).X) := hl.fst_nhds
  filter_upwards [passE s qc qs hx (bLim s.hr hl) hT hL,s.unit] with n hn un
  rw [transfer un.1 un.2.2,neg_mul] at hn
  exact neg_neg_iff_pos.mp hn

omit [l.NeBot] in
theorem normalLim (qc : Q.c = 0) (qs : Q.s = 1) :
    Tendsto (fun n => normal (p n) (q n) (r n)) l (𝓝 R.s) := by
  have h := ((stepLimits s.hq).2.1.mul (stepLimits s.hr).2.1).sub
    (((stepLimits s.hp).1.mul (stepLimits s.hq).1).mul (stepLimits s.hr).1)
  simp only [qc,qs,mul_zero,zero_mul,one_mul,sub_zero] at h
  exact h

theorem bothUp (qc : Q.c = 0) (qs : Q.s = 1) (rc : R.c = 0) (rs : R.s = 1) : False := by
  let y : ℝ := S*F/2
  have ht : Target F y := by norm_num [Target,F,y,S]
  have hT : let T := lo (pureStep P) (pureStep Q) F y
            Target T.X (across (pureStep R) T) := by
    simp only [Target,across,lo,Pt.X,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,
      pureStep,rc,rs,qs,s.pc,s.ps,F,y,S]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [cLo,cHi]
  have hN := (normalLim s qc qs).eventually_const_lt (show 0 < R.s by rw [rs]; norm_num)
  obtain ⟨n,hn,hp,hn'⟩ := ((positiveProduct s qc qs rc ht hT).and
    ((passF s rc rs ht (target_in hT)).and hN)).exists
  exact (not_lt_of_ge (mul_neg_of_neg_of_pos hp hn').le) hn

theorem mixedF (qs : Q.s = -1) (rc : R.c = 0) (rs : R.s = 1)
    (hm : ∀ᶠ n in l, 0 < mark (p n) (q n) (r n)) : False := by
  have ht : Target (13/100) ((13/100)*mu) := by norm_num [Target,mu]
  have he : inboxU (pureStep R) (lo (pureStep P) (pureStep Q) (13/100) ((13/100)*mu)) := by
    simp only [inboxU,InBox,across,lo,Pt.X,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,
      pureStep,rc,rs,qs,s.pc,s.ps,mu,S]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [cLo,cHi]
  obtain ⟨n,hn,hp⟩ := ((passF s rc rs ht he).and hm).exists
  exact (not_lt_of_ge hn.le) hp

theorem mixedE (qc : Q.c = 0) (qs : Q.s = 1) (rc : R.c = 0) (rs : R.s = -1)
    (hm : ∀ᶠ n in l, 0 < mark (p n) (q n) (r n)) : False := by
  have ht : Target (13/100) ((13/100)*mu) := by norm_num [Target,mu]
  have hT : let T := lo (pureStep P) (pureStep Q) (13/100) ((13/100)*mu)
            Target T.X (across (pureStep R) T) := by
    simp only [Target,across,lo,Pt.X,Pt.Y,Pt.Z,Step.c,Step.s,Step.x,Step.z,
      pureStep,rc,rs,qs,s.pc,s.ps,mu,S]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [cLo,cHi]
  have hN := (normalLim s qc qs).eventually_lt_const (show R.s < 0 by rw [rs]; norm_num)
  obtain ⟨n,hn,hp,hn'⟩ := ((positiveProduct s qc qs rc ht hT).and (hm.and hN)).exists
  exact (not_lt_of_ge (mul_neg_of_pos_of_neg hp hn').le) hn

end Prism.Endgame
