module

public import Prism.Patches

/-! Local plane intersections as the height of the prism tends to zero.
All coordinates used for the intersections at positive height are computed
in the actual frames of the plates. -/

@[expose] public noncomputable section
namespace Prism.AngleTest
open Set Filter Topology

theorem sPos : 0 < S := by norm_num [S]

theorem csq : C^2 + S^2 = 1 := by
  unfold C
  rw [Real.sq_sqrt (by norm_num [S] : 0 ≤ 1 - S^2)]
  ring

theorem cosBounds : 1 - S^2 ≤ C ∧ C ≤ 1-S^2/2 := by
  have hn : 0 ≤ C := Real.sqrt_nonneg _
  have cs := csq
  unfold S at *
  constructor <;> nlinarith

theorem cLo : 0.999 < C := lt_of_lt_of_le (by norm_num [S]) cosBounds.1
theorem cHi : C ≤ 1 := le_trans cosBounds.2 (by norm_num [S])

theorem smallTurn {P : Turn} (h : P.Valid) (hu : P.u ≤ cut) :
    C ≤ P.c ∧ P.c ≤ 1 ∧ 0 ≤ P.s ∧ P.s ≤ S := by
  have hcut : (cut : ℝ) ≤ 1 := by unfold cut; linarith [cLo]
  obtain ⟨hc, hs⟩ := h.first (le_trans hu (by linarith))
  unfold cut at hu
  have lo : C ≤ P.c := by linarith
  refine ⟨lo, by linarith [h.hu.1], hs, ?_⟩
  have high := sq_le_sq₀ (lt_trans (by norm_num) cLo).le
    (le_trans (lt_trans (by norm_num) cLo).le lo)
  exact (sq_le_sq₀ hs sPos.le).mp (by linarith [h.unit, csq, high.mpr lo])

theorem atTurn {P : Turn} (h : P.Valid) (hu : P.u = cut) : P.c = C ∧ P.s = S := by
  obtain ⟨lo, hi, h0, h1⟩ := smallTurn h hu.le
  have hcut : (cut : ℝ) ≤ 1 := by unfold cut; linarith [cLo]
  have hc := (h.first (hu.le.trans (by linarith))).1
  have he : P.c = C := by unfold cut at hu; linarith
  refine ⟨he, le_antisymm h1 ((sq_le_sq₀ sPos.le h0).mp ?_)⟩
  have hy := h.unit
  rw [he] at hy
  linarith [csq]

theorem laterTurn {P : Turn} (h : P.Valid) (hu : cut ≤ P.u) (hu1 : P.u < 1) :
    0 < P.c ∧ P.c ≤ 1 ∧ S ≤ P.s ∧ P.s ≤ 1 := by
  obtain ⟨hc, hs⟩ := h.first (by linarith)
  unfold cut at hu
  have hlo : 0 < P.c := by linarith
  have hhi : P.c ≤ C := by linarith
  refine ⟨hlo, le_trans hhi cHi, (sq_le_sq₀ sPos.le hs).mp ?_, ?_⟩
  · have := (sq_le_sq₀ hlo.le (hlo.le.trans hhi)).mpr hhi
    linarith [h.unit, csq]
  · nlinarith [h.unit, sq_nonneg P.c]

theorem earlyTurn {P : Turn} (h : P.Valid) (hu : P.u ≤ cut) (hs : S/5 ≤ P.s) :
    0.999 < P.c ∧ P.c ≤ 1-S^2/50 ∧ P.s ≤ S := by
  obtain ⟨lo, hi, h0, h1⟩ := smallTurn h hu
  have a : (S/5)^2 ≤ P.s^2 := (sq_le_sq₀ (by norm_num [S]) h0).mpr hs
  exact ⟨lt_of_lt_of_le cLo lo, by nlinarith only [a, h.unit, sq_nonneg (1-P.c)], h1⟩

theorem nearTurn {P : Turn} (h : P.Valid) (hu : P.u ≤ 1) (hs : P.s ≤ 1/10) :
    0.99 < P.c ∧ P.c ≤ 1 ∧ 0 ≤ P.s := by
  obtain ⟨hc, hp⟩ := h.first (by linarith)
  have hlo : 0 ≤ P.c := by linarith
  exact ⟨by nlinarith [h.unit], by linarith [h.hu.1], hp⟩

section
variable {ι : Type} {l : Filter ι}
variable {p q : ι → Step} {P Q : Turn}

/-- The entries of the actual rotations and translations converge. -/
theorem stepLimits (hp : Tendsto p l (𝓝 (pureStep P))) :
    Tendsto (fun n => (p n).c) l (𝓝 P.c) ∧ Tendsto (fun n => (p n).s) l (𝓝 P.s) ∧
    Tendsto (fun n => (p n).x) l (𝓝 0) ∧ Tendsto (fun n => (p n).z) l (𝓝 0) :=
  ⟨hp.snd_nhds.fst_nhds.fst_nhds, hp.snd_nhds.fst_nhds.snd_nhds, hp.snd_nhds.snd_nhds.fst_nhds, hp.snd_nhds.snd_nhds.snd_nhds⟩

private theorem rect {x y a b c d : ℝ} {X Y : ι → ℝ}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : a < x ∧ x < b ∧ c < y ∧ y < d) :
    ∀ᶠ n in l, a < X n ∧ X n < b ∧ c < Y n ∧ Y n < d := by
  exact (hx.eventually_const_lt h.1).and ((hx.eventually_lt_const h.2.1).and
    ((hy.eventually_const_lt h.2.2.1).and (hy.eventually_lt_const h.2.2.2)))

variable {x y : ℝ} {X Y : ι → ℝ}

theorem primaryH_eventually (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : primaryH x y) : ∀ᶠ n in l, primaryH (X n) (Y n) := by
  rcases h with h | h
  · exact (rect hx hy h).mono fun _ hm => Or.inl hm
  · exact (rect hx hy h).mono fun _ hm => Or.inr hm

theorem primaryV_eventually (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : primaryV x y) : ∀ᶠ n in l, primaryV (X n) (Y n) := by
  rcases h with h | h
  · exact (rect hx hy h).mono fun _ hm => Or.inl hm
  · exact (rect hx hy h).mono fun _ hm => Or.inr hm

theorem otherH_eventually (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : otherH x y) : ∀ᶠ n in l, otherH (X n) (Y n) := by
  rcases h with h | h
  · exact (rect hx hy h).mono fun _ hm => Or.inl hm
  · exact (rect hx hy h).mono fun _ hm => Or.inr hm

theorem otherV_eventually (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : otherV x y) : ∀ᶠ n in l, otherV (X n) (Y n) := by
  rcases h with h | h
  · exact (rect hx hy h).mono fun _ hm => Or.inl hm
  · exact (rect hx hy h).mono fun _ hm => Or.inr hm

theorem lowerTip_eventually {vert : Bool} (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : lowerTip vert x y) : ∀ᶠ n in l, lowerTip vert (X n) (Y n) := by
  cases vert <;> simp only [lowerTip, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    exact rect hx hy h

theorem lowerRoot_eventually {vert : Bool} (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (h : lowerRoot vert x y) : ∀ᶠ n in l, lowerRoot vert (X n) (Y n) := by
  cases vert <;> simp only [lowerRoot, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    exact rect hx hy h

/-- Intersect two actual upper planes. The four material coordinates tend to
those of the test crossing. The second identity is the reflected version for
the corner at the far end of the first edge. -/
theorem upperHit (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hs : 0 < Q.s) (he : x*P.s = y*Q.s) :
    ∃ (f g k : ι → ℝ), Tendsto f l (𝓝 (y*Q.c)) ∧ Tendsto g l (𝓝 (x*P.c)) ∧
       Tendsto k l (𝓝 y) ∧ ∀ᶠ n in l,
       up (p n) x (f n) = sideUp (q n) (g n) (k n) ∧
       up (p n) x (1-f n) = farUp true (q n) (g n) (1-k n) := by
  obtain ⟨pc,ps,px,pz⟩ := stepLimits hp
  obtain ⟨qc,qs,qx,qz⟩ := stepLimits hq
  let k := fun n => ((p n).s*x+(p n).z-(q n).z)/(q n).s
  let f := fun n => (q n).c*k n+(q n).x
  let g := fun n => (p n).c*x+(p n).x
  have hk : Tendsto k l (𝓝 y) := by
    have e : (P.s*x+0-0)/Q.s = y := (div_eq_iff hs.ne').mpr (by linarith)
    have ht := (((ps.mul_const x).add pz).sub qz).div qs hs.ne'
    rw [e] at ht
    exact ht
  have hf : Tendsto f l (𝓝 (y*Q.c)) := by
    have ht := (qc.mul hk).add qx
    rw [add_zero,mul_comm Q.c] at ht
    exact ht
  have hg : Tendsto g l (𝓝 (x*P.c)) := by
    have ht := (pc.mul_const x).add px
    rw [add_zero,mul_comm P.c] at ht
    exact ht
  refine ⟨f,g,k,hf,hg,hk,?_⟩
  filter_upwards [qs.eventually_ne hs.ne'] with n hn
  have eq : (q n).s*k n + (q n).z = (p n).s*x+(p n).z := by
    unfold k
    rw [mul_div_cancel₀ _ hn]
    ring
  change (g n, f n, (p n).s*x+(p n).z) = (g n, f n, (q n).s*k n + (q n).z) ∧ _
  refine ⟨by rw [eq], ?_⟩
  simp only [farUp, ite_true, sub_sub_cancel]
  rw [eq]
  rfl

/-- Intersect the actual lower plane of the branch with the fixed root. -/
theorem lowerHit (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hs : 0 < Q.s) (hc : 0 < P.c) (he : P.s*x = P.c*(Q.s*y)) :
    ∃ (f g k : ι → ℝ), Tendsto f l (𝓝 y) ∧ Tendsto g l (𝓝 (P.c*x+P.s*(Q.s*y))) ∧
       Tendsto k l (𝓝 (Q.c*y)) ∧ ∀ᶠ n in l,
       lo (p n) (q n) x (f n) = base (g n) (k n) := by
  obtain ⟨pc,ps,px,pz⟩ := stepLimits hp
  obtain ⟨qc,qs,qx,qz⟩ := stepLimits hq
  let f := fun n => ((p n).s*x+(p n).z-(p n).c*(q n).z)/((p n).c*(q n).s)
  let g := fun n => (p n).c*x+(p n).s*((q n).s*f n+(q n).z)+(p n).x
  let k := fun n => (q n).c*f n+(q n).x
  have hf : Tendsto f l (𝓝 y) := by
    have e : (P.s*x+0-P.c*0)/(P.c*Q.s) = y :=
      (div_eq_iff (mul_pos hc hs).ne').mpr (by linarith)
    have ht := (((ps.mul_const x).add pz).sub (pc.mul qz)).div (pc.mul qs) (mul_pos hc hs).ne'
    rw [e] at ht
    exact ht
  have hg : Tendsto g l (𝓝 (P.c*x+P.s*(Q.s*y))) := by
    have ht := ((pc.mul_const x).add (ps.mul ((qs.mul hf).add qz))).add px
    rw [add_zero, add_zero] at ht
    exact ht
  have hk : Tendsto k l (𝓝 (Q.c*y)) := by
    have ht := (qc.mul hf).add qx
    rw [add_zero] at ht
    exact ht
  refine ⟨f,g,k,hf,hg,hk,?_⟩
  filter_upwards [(pc.mul qs).eventually_ne (mul_pos hc hs).ne'] with n hn
  have eq : f n*((p n).c*(q n).s) = (p n).s*x+(p n).z-(p n).c*(q n).z :=
    div_mul_cancel₀ _ hn
  change (g n, k n, (p n).s*x-(p n).c*((q n).s*f n+(q n).z)+(p n).z) = (g n,k n,0)
  rw [show (p n).s*x-(p n).c*((q n).s*f n+(q n).z)+(p n).z = 0 by linarith]
end
end Prism.AngleTest
