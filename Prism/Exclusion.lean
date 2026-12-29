module

public import Prism.Ray

@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

variable {ι : Type} {l : Filter ι} [l.NeBot] {p q r v : ι → Step}
    {P Q R : Turn} {D : Tiles} {i : Side} {a : Bool}

theorem distinct (s : Setting D i a l p q r v P Q R) (qc : Q.c < 0) (rc : R.c < 0)
    (hz : 0 ≤ mark (pureStep P) (pureStep Q) (pureStep R)) : False := by
  obtain ⟨m,hm,hm',ha,hroot,bp,bu,bl⟩ := doRay s qc rc hz
  obtain ⟨xl,xh⟩ := xBounds s.vq hm hm'
  have et := EBounds i
  have b1 : bFac Q R m < 0.07 := by unfold mu at hm'; unfold S at bu; linarith
  by_cases h : 0.000000001 ≤ m
  · have hY : 0.037*S^2 < E i*m ∧ E i*m < 0.018 := by
      unfold mu at hm'; unfold S; constructor <;> nlinarith [et.1,et.2]
    have hT : E i - 0.005 < E i*xFac Q m ∧ E i*xFac Q m < E i + 0.005 ∧
        0 < E i*bFac Q R m ∧ E i*bFac Q R m < 0.018 := by
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [et.1,et.2]
    obtain ⟨hy,hx,hb,he⟩ := rayLimits s (E i) ha (hroot _)
    have hhit := (s.safe.and (s.unit.and (he.and ((hy.eventually_const_lt hY.1).and
      ((hy.eventually_lt_const hY.2).and (rectLim hx hb hT))))))
    obtain ⟨n,hs,un,hn,yl,yh,xl',xh',bl',bh'⟩ := hhit.exists
    exact hs.lu _ _ _ _ (s.hd.coreL i _ _ (by linarith [et.1]) (by linarith [et.2]) yl yh.le)
      (s.hd.mateE i _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) bl' bh'.le) (upperInv un.2.2 hn)
  · have hY : 0 < F*m ∧ F*m < 0.018 := by unfold F; constructor <;> linarith
    have hT : InBox (F*xFac Q m) (F*bFac Q R m) := by
      unfold F InBox S; unfold S at bl; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    obtain ⟨hy,hx,hb,he⟩ := rayLimits s F ha (hroot _)
    have hhit := (s.safe.and (s.unit.and (he.and ((hy.eventually_const_lt hY.1).and
      ((hy.eventually_lt_const hY.2).and (rectLim hx hb hT))))))
    obtain ⟨n,hs,un,hn,yl,yh,xl',xh',bl',bh'⟩ := hhit.exists
    exact hs.lu _ _ _ _ (s.hd.leafF i F _ (by norm_num) yl yh.le)
      (s.hd.coreU i _ _ xl'.le xh'.le bl' bh'.le) (upperInv un.2.2 hn)

theorem exclude (s : Setting D i a l p q r v P Q R)
    (phase : Q.c ≤ 0 ∧ R.c ≤ 0 ∧ 0 ≤ mark (pureStep P) (pureStep Q) (pureStep R) ∧
    (Q.c=0 → Q.s=1 ∨ (Q.s= -1 ∧ R.s=1 ∧ R.c=0)) ∧
    (R.c=0 → R.s=1 ∨ (R.s= -1 ∧ Q.s=1 ∧ Q.c=0)) ∧
    (((Q.s= -1 ∧ R.s=1) ∨ (Q.s=1 ∧ R.s= -1)) → ∀ᶠ n in l, 0 < mark (p n) (q n) (r n))) :
    False := by
  obtain ⟨qc,rc,hz,hq,hr,hm⟩ := phase
  rcases qc.eq_or_lt with q0|qn
  · rcases hq q0 with qs|⟨qs,rs,r0⟩
    · rcases rc.eq_or_lt with r0|rn
      · rcases hr r0 with rs|⟨rs,_⟩
        · exact bothUp s q0 qs r0 rs
        · exact mixedE s q0 qs r0 rs (hm (.inr ⟨qs,rs⟩))
      exact eCross s q0 qs rn
    exact mixedF s qs r0 rs (hm (.inl ⟨qs,rs⟩))
  · rcases rc.eq_or_lt with r0|rn
    · rcases hr r0 with rs|⟨_,_,q0⟩
      · exact fCross s r0 rs qn
      exact qn.ne q0
    exact distinct s qn rn hz

end Prism.Endgame
