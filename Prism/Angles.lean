module

public import Prism.Transport
public import Prism.Clipping

/-! Limit of the phase inequality. The strict sign when the comparison
is on a full turn belongs to the actual plates before taking the limit. -/

@[expose] public noncomputable section
namespace Prism
open Set Filter Topology Phase

namespace Phase
open AngleTest

variable {P Q R : Turn}

private theorem cos_left (hQ : Q.Valid) (hu : 1 ≤ Q.u) (hu' : Q.u ≤ 3) : Q.c ≤ 0 := by
  rcases le_total Q.u 2 with e|e
  · linarith [(hQ.first e).1]
  · linarith [(hQ.second e).1]

private theorem quarter (hQ : Q.Valid) (hR : R.Valid) (hv : 1 ≤ R.u)
    (hw : Q.u + R.u ≤ 4) (h : Q.c=0) :
    Q.s=1 ∨ (Q.s= -1 ∧ R.s=1 ∧ R.c=0) := by
  have hh := hQ.unit
  rw [h] at hh
  rcases le_total Q.u 2 with e|e
  · left; nlinarith [(hQ.first e).2]
  obtain ⟨hc,hs⟩ := hQ.second e
  have hr : R.u=1 := by linarith
  obtain ⟨rc,rs⟩ := hR.first (by linarith)
  have he : R.c=0 := by linarith
  exact Or.inr ⟨by nlinarith,by nlinarith [hR.unit],he⟩

private theorem co_lt (hQ : Q.Valid) (hR : R.Valid)
    (h : 4 < w Q R) (h' : w Q R ≤ 6) : co Q R < 1 := by
  apply lt_of_le_of_ne (cob hQ hR).2
  intro hf
  unfold co at hf
  have he : (Q.c-R.c)^2+(Q.s+R.s)^2=0 := by
    linear_combination hQ.unit + hR.unit - 2*hf
  have h0 : Q.c = R.c := by nlinarith only [he,sq_nonneg (Q.s+R.s)]
  have hs : Q.s + R.s = 0 := by nlinarith only [he,sq_nonneg (Q.c-R.c)]
  unfold w at h h'
  by_cases hq : Q.u ≤ 2
  · have hr := hR.second (by linarith)
    linarith [(hQ.first hq).1,hr.1]
  by_cases hr : R.u ≤ 2
  · linarith [(hQ.second (by linarith)).1,(hR.first hr).1]
  obtain ⟨qc,qs⟩ := hQ.second (by linarith)
  obtain ⟨rc,rs⟩ := hR.second (by linarith)
  have hq0 : Q.s = 0 := by linarith
  have e := hQ.unit
  rw [hq0] at e
  have qlo : -1 < Q.c := by linarith
  have qhi : Q.c ≤ 0 := by linarith
  nlinarith only [e,qlo,qhi]

private theorem rc_id (hQ : Q.Valid) : R.c = Q.c*co Q R + Q.s*si Q R := by
  unfold co si
  linear_combination -R.c*hQ.unit

def coeff (Q : Turn) := S + mu*(1-C)*Q.s

private theorem coeff_bounds (hQ : Q.Valid) : 0 < coeff Q ∧ coeff Q < mu/2 := by
  have e : |mu*(1-C)*Q.s| ≤ (1/30)*S^2*1 := by
    apply prod_bound _ (abs_le.mpr (sb hQ))
    unfold mu
    have hh := cosBounds
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr cHi))]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh.1]) (by norm_num)
  obtain ⟨a,b⟩ := abs_le.mp e
  unfold coeff
  unfold S mu at *
  constructor <;> linarith

private theorem pure_id (hc : P.c = C) (hs : P.s = S) :
    mark (pureStep P) (pureStep Q) (pureStep R) =
      x₀ * (R.c * coeff Q - mu * si Q R) := by
  simp only [mark,height,lo,Pt.Z,Pt.Y,Step.c,Step.s,Step.x,Step.z,
    pureStep,hc,hs,x₀,coeff,si]
  ring

private theorem too_far (hQ : Q.Valid) (hR : R.Valid) (hu : 1 ≤ Q.u) (hv : 1 ≤ R.u)
    (h : 4 < w Q R) (h' : w Q R ≤ 6) (hf : 1/4 ≤ co Q R) :
    R.c * coeff Q - mu * si Q R < 0 := by
  have gs := post hQ hR h.le h'
  have sg : 0 < si Q R := by
    have hf' := co_lt hQ hR h h'
    nlinarith only [gs,hf,hf',norm hQ hR]
  have e : R.c ≤ si Q R := by
    rcases le_or_gt R.c 0 with he|he
    · exact he.trans gs
    have h3 : 3 < R.u := lt_of_not_ge (fun hu' => he.not_ge (cos_left hR hv hu'))
    have q0 := cos_left hQ hu (by unfold w at h'; linarith)
    rw [rc_id hQ]
    linarith only [mul_nonpos_of_nonpos_of_nonneg q0 (show 0 ≤ co Q R by linarith),
      mul_le_mul_of_nonneg_right (sb hQ).2 gs]
  obtain ⟨cl,ch⟩ := coeff_bounds hQ
  linarith only [mul_le_mul_of_nonneg_right e cl.le,
    mul_lt_mul_of_pos_left (ch.trans (by norm_num [mu] : mu/2 < mu)) sg]

private theorem before (hQ : Q.Valid) (hR : R.Valid) (hqc : Q.c ≤ 0)
    (h : 2 ≤ w Q R) (h' : w Q R ≤ 4) (hf : co Q R ≤ 1/2) :
    0 ≤ R.c * coeff Q - mu * si Q R := by
  obtain ⟨cl,ch⟩ := coeff_bounds hQ
  have gs := mid hQ hR h h'
  rcases le_total (co Q R) 0 with e|e
  · have hh : si Q R ≤ R.c := by
      rw [rc_id hQ]
      linarith only [mul_nonneg_of_nonpos_of_nonpos hqc e,
        mul_le_mul_of_nonpos_right (sb hQ).2 gs]
    linarith only [mul_le_mul_of_nonneg_right hh cl.le,
      mul_le_mul_of_nonpos_right (ch.le.trans (by norm_num [mu] : mu/2 ≤ mu)) gs]
  · have hl : si Q R ≤ -1/2 := by nlinarith only [norm hQ hR,gs,e,hf]
    apply sub_nonneg.mpr
    calc
      mu * si Q R ≤ mu * (-1/2) := mul_le_mul_of_nonneg_left hl (by norm_num [mu])
      _ = -1 * (mu/2) := by ring
      _ ≤ -1 * coeff Q := mul_le_mul_of_nonpos_left ch.le (by norm_num)
      _ ≤ R.c * coeff Q := mul_le_mul_of_nonneg_right (cb hR).1 cl.le

theorem final_bound (hQ : Q.Valid) (hR : R.Valid)
    (hc : P.c = C) (hs : P.s = S) (hu : 1 ≤ Q.u) (hv : 1 ≤ R.u)
    (hg : 0 ≤ upper (w Q R) (co Q R) (mark (pureStep P) (pureStep Q) (pureStep R))) :
    w Q R ≤ 4 ∧ 0 ≤ mark (pureStep P) (pureStep Q) (pureStep R) := by
  have hw : 2 ≤ w Q R := by unfold w; linarith
  simp only [upper,le_max_iff,le_min_iff,sub_nonneg,pure_id hc hs] at hg
  rw [pure_id hc hs]
  rcases hg with ⟨hh,hf⟩|⟨_,hh,hf,hz⟩
  · have hf' : co Q R ≤ 1/2 := by
      rcases hf with he|he
      · linarith [w2 hQ hR (le_antisymm he hw)]
      · exact he
    have hqc := cos_left hQ hu (by unfold w at hh;linarith)
    exact ⟨hh,mul_nonneg (by norm_num [x₀]) (before hQ hR hqc hw hh hf')⟩
  · refine ⟨?_,hz⟩
    by_contra! h
    exact hz.not_gt (mul_neg_of_pos_of_neg (by norm_num [x₀])
      (too_far hQ hR hu hv h hh hf))

theorem equality_pair (hQ : Q.Valid) (hR : R.Valid)
    (he : (Q.s= -1 ∧ R.s=1) ∨ (Q.s=1 ∧ R.s= -1)) :
    2 < w Q R ∧ 1/2 < co Q R := by
  have aux (a : Turn) (va : a.Valid) (ha : a.s = 1) : a.c = 0 ∧ a.u = 1 := by
    have x : a.c = 0 := by nlinarith [va.unit]
    have y : a.u ≤ 2 := by by_contra! h;linarith [(va.second h.le).2]
    exact ⟨x, by linarith [(va.first y).1]⟩
  have aux' (a : Turn) (va : a.Valid) (ha : a.s = -1) : a.c = 0 ∧ a.u = 3 := by
    have x : a.c = 0 := by nlinarith [va.unit]
    have y : 2 ≤ a.u := by by_contra! h;linarith [(va.first h.le).2]
    exact ⟨x, by linarith [(va.second y).1]⟩
  unfold w co
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨x,y⟩ := aux' _ hQ a
    obtain ⟨z,t⟩ := aux _ hR b
    norm_num [x,y,z,t,a,b]
  · obtain ⟨x,y⟩ := aux _ hQ a
    obtain ⟨z,t⟩ := aux' _ hR b
    norm_num [x,y,z,t,a,b]

end Phase

/-- At the selected limiting configuration the two cosines are nonpositive.
In either rotational coincidence, the actual height comparison is eventually strict. -/
theorem phase_end {ι : Type} {l : Filter ι} [l.NeBot] {p q r : ι → Step} {P Q R : Turn}
    (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hr : Tendsto r l (𝓝 (pureStep R))) (hQ : Q.Valid) (hR : R.Valid)
    (hc : P.c = C) (hs : P.s = S) (hu : 1 ≤ Q.u) (hv : 1 ≤ R.u)
    (hg : ∀ᶠ n in l, UpperGood (q n).t (r n).t (mark (p n) (q n) (r n))) :
    Q.c ≤ 0 ∧ R.c ≤ 0 ∧ 0 ≤ mark (pureStep P) (pureStep Q) (pureStep R) ∧
    (Q.c=0 → Q.s=1 ∨ (Q.s= -1 ∧ R.s=1 ∧ R.c=0)) ∧
    (R.c=0 → R.s=1 ∨ (R.s= -1 ∧ Q.s=1 ∧ Q.c=0)) ∧
    (((Q.s= -1 ∧ R.s=1) ∨ (Q.s=1 ∧ R.s= -1)) → ∀ᶠ n in l, 0 < mark (p n) (q n) (r n)) := by
  have hw : Tendsto (fun n => w (q n).t (r n).t) l (𝓝 (w Q R)) :=
    hq.fst_nhds.fst_nhds.add hr.fst_nhds.fst_nhds
  have hf : Tendsto (fun n => co (q n).t (r n).t) l (𝓝 (co Q R)) :=
    (hq.fst_nhds.snd_nhds.fst_nhds.mul hr.fst_nhds.snd_nhds.fst_nhds).sub (hq.fst_nhds.snd_nhds.snd_nhds.mul hr.fst_nhds.snd_nhds.snd_nhds)
  have hz : Tendsto (fun n => mark (p n) (q n) (r n)) l
      (𝓝 (mark (pureStep P) (pureStep Q) (pureStep R))) := by
    let f : Step × Step × Step → ℝ := fun a => mark a.1 a.2.1 a.2.2
    have ct : Continuous f := by
      unfold f mark height Pt.Y Pt.Z lo Step.c Step.s Step.x Step.z;fun_prop
    have td := (ct.tendsto (pureStep P,pureStep Q,pureStep R)).comp
      (hp.prodMk_nhds (hq.prodMk_nhds hr))
    exact td
  have hg' : 0 ≤ upper (w Q R) (co Q R) (mark (pureStep P) (pureStep Q) (pureStep R)) := by
    let f : ℝ × ℝ × ℝ → ℝ := fun a => upper a.1 a.2.1 a.2.2
    have ct : Continuous f := by unfold f upper;fun_prop
    have td := (ct.tendsto (w Q R,co Q R,mark (pureStep P) (pureStep Q) (pureStep R))).comp
      (hw.prodMk_nhds (hf.prodMk_nhds hz))
    apply ge_of_tendsto td
    filter_upwards [hg] with i hi
    exact ((upper_pos _ _ _).mpr hi).le
  obtain ⟨le,hz'⟩ := final_bound hQ hR hc hs hu hv hg'
  unfold w at le
  refine ⟨cos_left hQ hu (by linarith),cos_left hR hv (by linarith),hz',
    quarter hQ hR hv le,quarter hR hQ hu (by linarith),?_⟩
  intro he
  obtain ⟨hw',hf'⟩ := equality_pair hQ hR he
  filter_upwards [hg,hw.eventually_const_lt hw',hf.eventually_const_lt hf'] with i hi a b
  rcases hi with ⟨_,e|e⟩|⟨_,_,_,hz0⟩
  · exact (e.not_ge a.le).elim
  · exact (e.not_ge b.le).elim
  · exact hz0

end Prism
