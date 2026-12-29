module

public import Prism.FirstHit
public import Prism.Frames
public import Prism.Angles
public import Prism.Remote

/-! On the final approach to the first cut, the local phase condition
propagates. A positive final remote mark also forces a nonnegative mark
at a time when at least one of the remote tests is at threshold. -/
@[expose] public noncomputable section
namespace Prism
open Set MotionTimes

namespace MotionTimes

theorem activeWindow {L T : ℝ} {v q : ℝ → Step} (hLT : L ≤ T)
    (hv : ContinuousOn v (Icc L T)) (hq : ContinuousOn q (Icc L T))
    (ok : ∀ t ∈ Icc L T, (q t).t.Valid) (hV : (v T).t.u ≤ cut)
    (hu : (q T).t.u ≤ 1) (hs : (q T).t.s ≤ 1/10) :
    ∃ t ∈ Icc L T, (t = L ∨ (v t).t.u = cut ∨ (q t).t.s = 1/10) ∧
      ∀ x ∈ Icc t T, (v x).t.u ≤ cut ∧ (q x).t.u ≤ 1 ∧ (q x).t.s ≤ 1/10 := by
  let f (x : ℝ) := max ((v x).t.u - cut) (max ((q x).t.u - 1) ((q x).t.s - 1/10))
  have hc : ContinuousOn f (Icc L T) :=
    maxCont (hv.fst.fst.sub continuousOn_const)
      (maxCont (hq.fst.fst.sub continuousOn_const) (hq.fst.snd.snd.sub continuousOn_const))
  have bound : ∀ x, f x ≤ 0 ↔ (v x).t.u ≤ cut ∧ (q x).t.u ≤ 1 ∧ (q x).t.s ≤ 1/10 := by
    intro x
    simp only [f,max_le_iff,sub_nonpos]
  obtain ⟨t,ht,he,hb⟩ := active hLT hc ((bound T).mpr ⟨hV,hu,hs⟩)
  refine ⟨t,ht,he.imp_right ?_,fun x hx => (bound x).mp (hb x hx)⟩
  intro heq
  rcases max_eq_iff.mp heq with e|e
  · exact Or.inl (sub_eq_zero.mp e.1)
  rcases max_eq_iff.mp e.1 with h|h
  · have eq := sub_eq_zero.mp h.1
    have vt := ok t ht
    obtain ⟨ec,sp⟩ := vt.first (by linarith only [eq])
    have ss := ((bound t).mp (hb t ⟨le_rfl,ht.2⟩)).2.2
    exfalso
    nlinarith only [eq,ec,sp,ss,vt.unit]
  · exact Or.inr (sub_eq_zero.mp h.1)

/-- The reference point is inside the material patches whenever its
normal separation is tested and its projected rotation is in range. -/
theorem mark_ne {D : Tiles} {i : Side} {a : Bool} {p q r v : Step}
    (hd : Patches D) (hs : Safe D i a p q r v) (hp : p.OK 0.00000000000001)
    (hq : q.OK 0.00000000000001) (hr : r.OK 0.00000000000001)
    (hu : p.t.u ≤ cut) (hco : 1/4 ≤ q.t.c*r.t.c - q.t.s*r.t.s) :
    mark p q r ≠ 0 := by
  intro hz
  have inv := Endgame.upperInv (r := r) (T := lo p q (13/100) ((13/100)*mu)) hr.unit hz
  have co : q.t.c*r.t.c - q.t.s*r.t.s ≤ 1 := by
    nlinarith only [hq.valid.unit,hr.valid.unit,sq_nonneg (q.t.c-r.t.c),sq_nonneg (q.t.s+r.t.s)]
  obtain ⟨hy,hx⟩ := phase_bounds hp hq hr hu
  obtain ⟨xl,xh⟩ := abs_lt.mp hx
  obtain ⟨yl,yh⟩ := abs_lt.mp hy
  exact hs.lu _ _ _ _
    (hd.coreL i _ _ (by norm_num) (by norm_num) (by norm_num [S,mu]) (by norm_num [mu]))
    (hd.coreU i _ _ (by linarith only [xl]) (by linarith only [xh])
      (by unfold S mu; unfold mu at yl; linarith only [yl,hco])
      (by unfold mu; unfold mu at yh; linarith only [yh,co])) inv

theorem initialSign {h : ℝ} (hh : 0 < h) (a : Bool) :
    remoteMark a (foldedStep h) (foldedStep h) (foldedStep h) < 0 := by
  cases a <;> simpa [remoteMark,remoteHeight,lo,foldedStep,Step.c,Step.s,Step.x,Step.z,
    Pt.X,Pt.Y,Pt.Z] using hh

end MotionTimes

theorem hit_phase {D : Tiles} {h ε T : ℝ} {m : Trajectory D h ε} {i : Side} {a : Bool}
    (hd : Patches D) (hh : Hit m i a T) (hr : 0.99 ≤ (m.upper (mate i) T).t.u) :
    let p := m.upper i; let q := m.lower i; let r := m.upper (mate i); let v := m.upper (other i a)
    UpperGood (q T).t (r T).t (mark (p T) (q T) (r T)) ∧
    ((q T).t.u ≤ 1 → (q T).t.s ≤ 1/10 → 0 < remoteMark a (p T) (q T) (v T) →
      ∃ t ∈ interval, (p t).t.u ≤ cut ∧ (v t).t.u ≤ cut ∧ (q t).t.u ≤ 1 ∧ (q t).t.s ≤ 1/10 ∧
        ((v t).t.u = cut ∨ (q t).t.s = 1/10 ∨ ((p t).t.u = cut ∧ 20*S ≤ (q t).t.s)) ∧
        0 ≤ remoteMark a (p t) (q t) (v t)) := by
  intro p q r v
  obtain ⟨L,hL,hleft,prior⟩ := hh.tail hr
  have sub : Icc L T ⊆ interval := Icc_subset_Icc hL.1 hh.1.2
  have hL' : L ∈ Icc L T := ⟨le_rfl,hL.2⟩
  have hT' : T ∈ Icc L T := ⟨hL.2,le_rfl⟩
  have op : ∀ t ∈ Icc L T, (p t).OK 0.00000000000001 :=
    fun t ht => (m.okU i t (sub ht)).mono m.small
  have oq : ∀ t ∈ Icc L T, (q t).OK 0.00000000000001 :=
    fun t ht => (m.okL i t (sub ht)).mono m.small
  have orr : ∀ t ∈ Icc L T, (r t).OK 0.00000000000001 :=
    fun t ht => (m.okU (mate i) t (sub ht)).mono m.small
  have start : ((q L).t.u = 0 ∧ (r L).t.u = 0) ∨ ((p L).t.u = cut ∧ (r L).t.u ≤ cut) := by
    rcases hleft with e|e
    · left
      simp [q,r,e,m.initL,m.initU,Step.t,Turn.u,foldedStep]
    · exact Or.inr e
  have phases := phase_on isPreconnected_Icc hL' hT' ((m.uc i).mono sub) ((m.lc i).mono sub)
    ((m.uc (mate i)).mono sub) op oq orr prior start hr
    (fun t ht => mark_ne hd (m.safe i a t (sub ht)) (op t ht) (oq t ht) (orr t ht) (prior t ht))
  refine ⟨(phases T hT').1,?_⟩
  intro qu qs positive
  obtain ⟨t,ht,atLeft,bounds⟩ := activeWindow hL.2 ((m.uc (other i a)).mono sub)
    ((m.lc i).mono sub) (fun x hx => (oq x hx).valid) hh.2.2.2.1 qu qs
  have sub' : Icc t T ⊆ Icc L T := Icc_subset_Icc ht.1 le_rfl
  have allsub := sub'.trans sub
  have heps : ε ≤ 1/10^14 := m.small.trans (by norm_num)
  have nonneg : 0 ≤ remoteMark a (p t) (q t) (v t) := by
    by_contra! hneg
    exact positive.asymm (remote_path hd ht.2 ((m.uc i).mono allsub) ((m.lc i).mono allsub)
      ((m.uc (other i a)).mono allsub) (fun x hx => m.safe i a x (allsub hx))
      (fun x hx => ⟨(m.okU i x (allsub hx)).mono heps, (m.okL i x (allsub hx)).mono heps,
        (m.okU (other i a) x (allsub hx)).mono heps⟩)
      (fun x hx => ⟨prior x (sub' hx),bounds x hx⟩) hneg)
  obtain ⟨xv,xq,xs⟩ := bounds t ⟨le_rfl,ht.2⟩
  refine ⟨t,sub ht,prior t ht,xv,xq,xs,?_,nonneg⟩
  rcases atLeft with e|e|e
  · subst t
    rcases hleft with he|⟨he,hf⟩
    · exfalso
      simp only [p,q,v,he,m.initU,m.initL] at nonneg
      exact (initialSign m.pos a).not_ge nonneg
    · exact Or.inr (Or.inr ⟨he,phase_start (op L hL') (oq L hL') (orr L hL') he hf xq
        (phases L hL').2⟩)
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

end Prism
