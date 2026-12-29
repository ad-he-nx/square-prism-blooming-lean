module

public import Prism.RemotePath

/-! Initial and terminal order tests. The two disjoint inspections use
different abscissae, so their upper material patches never conflict. -/
@[expose] public noncomputable section
namespace Prism
open Set Filter Topology AngleTest Remote

namespace Remote

variable {P Q V : Turn}

/-- At the left endpoint of the comparison interval, every possible
active constraint gives a strictly negative ideal sign. -/
theorem idealStart (hpv : P.Valid) (hqv : Q.Valid) (hvv : V.Valid)
    (hpu : P.u ≤ cut) (hvu : V.u ≤ cut) (hqu : Q.u ≤ 1) (hqs : Q.s ≤ 1/10)
    (bar : V.u = cut ∨ Q.s = 1/10 ∨ (P.u = cut ∧ 20*S ≤ Q.s)) (a : Bool) :
    remoteMark a (pureStep P) (pureStep Q) (pureStep V) < 0 := by
  obtain ⟨pc,pc',ps,ps'⟩ := smallTurn hpv hpu
  obtain ⟨vc,vc',vs,_⟩ := smallTurn hvv hvu
  obtain ⟨_,qc',qs⟩ := nearTurn hqv hqu hqs
  have pl : 0.999 < P.c := lt_of_lt_of_le cLo pc
  have vl : 0 < V.c := lt_of_lt_of_le (lt_trans (by norm_num) cLo) vc
  let x := startX a
  have hxl : 0 ≤ x := by cases a <;> norm_num [x,startX]
  have hxh : x ≤ 0.31 := by cases a <;> norm_num [x,startX]
  have p₁ := mul_le_mul pc' hxh hxl (by norm_num)
  have p₂ := mul_le_mul ps' hqs qs sPos.le
  have p₃ := mul_le_mul ps' hxh hxl sPos.le
  let d := 1 - (if a then Q.c*0.02 else P.c*x+P.s*(Q.s*0.02))
  have hd : 0.5 < d := by
    unfold d
    split
    · linarith only [qc']
    · unfold S at p₂
      linarith only [p₁,p₂]
  let z := P.s*x-P.c*(Q.s*0.02)
  suffices hh : V.c*z - V.s*d < 0 by
    simpa only [remoteMark, remoteHeight, lo, pureStep, Pt.X, Pt.Y, Pt.Z, Step.z, Step.x, Step.c,
      Step.s, sub_zero, add_zero, x, d, z] using hh
  rcases bar with h | h
  · have eq := (atTurn hvv h).2
    have qpos := mul_nonneg (show 0 ≤ P.c by linarith) qs
    have zhi : z ≤ S*0.31 := by unfold z; linarith only [qpos,p₃]
    have vz := mul_le_mul_of_nonneg_left zhi vl.le
    have vu := mul_le_mul_of_nonneg_right vc' (show 0 ≤ S*0.31 by positivity)
    have ds := mul_lt_mul_of_pos_left hd sPos
    rw [eq]
    unfold S at ds vz vu ⊢
    linarith only [ds,vz,vu]
  · have qhi : 20*S ≤ Q.s := h.elim (fun h => by rw [h];norm_num [S]) And.right
    have vhi := mul_le_mul pl.le qhi (show 0 ≤ 20*S by positivity) (show 0 ≤ P.c by linarith)
    have zn : z < 0 := by
      unfold z
      unfold S at p₃ vhi
      linarith only [p₃,vhi]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg vl zn).trans_le
      (mul_nonneg vs (by linarith only [hd])))

/-- At the right endpoint, use a point close to the rim. Its height is
strictly positive even at the largest permitted tilt of the far plate. -/
theorem idealEnd (hpc : P.c = C) (hps : P.s = S) (hqv : Q.Valid) (hvv : V.Valid)
    (hvu : V.u ≤ cut) (hqu : Q.u ≤ 1) (hqs : Q.s ≤ 1/10) (a : Bool)
    (ha : a = true → V.s ≤ S/5) :
    0 < remoteHeight a (pureStep P) (pureStep Q) (pureStep V) (endX a) (10*S^2) := by
  obtain ⟨vc,_,vs,vs'⟩ := smallTurn hvv hvu
  obtain ⟨qc,_,qs⟩ := nearTurn hqv hqu hqs
  have pl : 0.999 < P.c := hpc.symm ▸ cLo
  have pu : P.c ≤ 1 := hpc.symm ▸ cHi
  have vl : 0.999 < V.c := lt_of_lt_of_le cLo vc
  have v0 : 0 < V.c := by linarith
  have pq := mul_le_mul pu hqs qs (by norm_num)
  have yb : 0 ≤ 10*S^2 := by norm_num [S]
  have pq' := mul_le_mul_of_nonneg_right pq yb
  have qy := mul_nonneg qs yb
  have py := mul_nonneg sPos.le qy
  simp only [remoteHeight, lo, pureStep, Pt.X, Pt.Y, Pt.Z, Step.z, Step.x, Step.c,
    Step.s, sub_zero, add_zero, hps]
  cases a
  · simp only [endX, Bool.false_eq_true, ite_false]
    have z : 0.69*S ≤ S*0.70-P.c*(Q.s*(10*S^2)) := by
      unfold S at pq' ⊢
      linarith only [pq']
    have dist : 1 - (P.c*0.70+S*(Q.s*(10*S^2))) ≤ 0.31 := by
      unfold S at py ⊢
      linarith only [pl,py]
    have zl := mul_le_mul vl.le z (show 0 ≤ 0.69*S by positivity) v0.le
    have du := mul_le_mul_of_nonneg_left dist vs
    unfold S at zl du vs' ⊢
    linarith only [zl,du,vs']
  · simp only [endX, ite_true]
    have z : 0.24*S ≤ S*0.25-P.c*(Q.s*(10*S^2)) := by
      unfold S at pq' ⊢
      linarith only [pq']
    have q0 : 0 ≤ Q.c := by linarith
    have dist : 1 - Q.c*(10*S^2) ≤ 1 := sub_le_self _ (mul_nonneg q0 yb)
    have zl := mul_le_mul vl.le z (show 0 ≤ 0.24*S by positivity) v0.le
    have du := mul_le_mul_of_nonneg_left dist vs
    have hs := ha rfl
    unfold S at zl du hs ⊢
    linarith only [zl,du,hs]
end Remote

variable {D : Tiles} {i : Side} {a : Bool}
variable {ι : Type} {l : Filter ι} {p q r v : ι → Step} {P Q V : Turn}

theorem remote_start
    (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hv : Tendsto v l (𝓝 (pureStep V))) (hpv : P.Valid) (hqv : Q.Valid) (hvv : V.Valid)
    (hpu : P.u ≤ cut) (hvu : V.u ≤ cut) (hqu : Q.u ≤ 1) (hqs : Q.s ≤ 1/10)
    (bar : V.u = cut ∨ Q.s = 1/10 ∨ (P.u = cut ∧ 20*S ≤ Q.s)) (a : Bool) :
    ∀ᶠ n in l, remoteMark a (p n) (q n) (v n) < 0 :=
  (limitHeight hp hq hv a (startX a) 0.02).eventually_lt_const
    (idealStart hpv hqv hvv hpu hvu hqu hqs bar a)

theorem remote_end (hd : Patches D)
    (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hv : Tendsto v l (𝓝 (pureStep V))) (hs : ∀ᶠ n in l, Safe D i a (p n) (q n) (r n) (v n))
    (hpc : P.c = C) (hps : P.s = S) (hqv : Q.Valid) (hvv : V.Valid)
    (hvu : V.u ≤ cut) (hqu : Q.u ≤ 1) (hqs : Q.s ≤ 1/10) (ha : a = true → V.s ≤ S/5) :
    ∀ᶠ n in l, 0 < remoteMark a (p n) (q n) (v n) := by
  have hm := (limitHeight hp hq hv a (endX a) (10*S^2)).eventually_const_lt
    (idealEnd hpc hps hqv hvv hvu hqu hqs a ha)
  filter_upwards [hs, eventualWindow hp hq hv hpc hps hqv hvv hvu hqu hqs,hm] with n hn hw he
  exact endToMark hd hn hw he

end Prism
