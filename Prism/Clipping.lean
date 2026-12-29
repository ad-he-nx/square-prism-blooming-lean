module

public import Prism.Turns

/-! A short strip has two independent hinge rotations. The comparison of
the two incident plates below both controls the rotation of the output plate
and selects a continuous nonwrapping parameter for its clipped turn. -/

@[expose] public noncomputable section
namespace Prism
open Set
namespace Phase

theorem rot (j : Joint) : rotate j = (-co j.1 j.2, -si j.1 j.2) := by
  simp only [rotate, co, si, neg_sub]

theorem rot_norm {j : Joint} (hj : j.Legal) :
    (rotate j).1^2 + (rotate j).2^2 = 1 := by
  simpa only [rot, neg_sq] using norm hj.left hj.right

private theorem cos_sin_1 {j : Joint} (hj : j.Legal)
    (h : j.1.u + j.2.u = 2 ∨ j.1.u + j.2.u = 6) : rotate j = (1,0) := by
  have hc : co j.1 j.2 = -1 := h.elim (w2 hj.left hj.right) (w6 hj.left hj.right)
  have hs := cszero hj.left hj.right (.inr hc)
  simp [rot, hc, hs]

private theorem cos_sin_2 {j : Joint} (hj : j.Legal) (h : j.1.u + j.2.u = 4) :
    rotate j = (-1,0) := by
  have hc := w4 hj.left hj.right h
  have hs := cszero hj.left hj.right (.inl hc)
  simp [rot, hc, hs]

theorem clip_cont {α : Type*} [TopologicalSpace α] {J : α → Joint} (h : Continuous J)
    (hl : ∀ a, (J a).Legal) : Continuous (fun a => clip (J a)) := by
  have hw : Continuous (fun a => (J a).1.u + (J a).2.u) := by unfold Turn.u; fun_prop
  have hr : Continuous (fun a => rotate (J a)) := by unfold rotate Turn.c Turn.s; fun_prop
  have h6 : Continuous (fun a => if (J a).1.u + (J a).2.u ≤ 6 then
      (3+(rotate (J a)).1,rotate (J a)) else (4,1,0)) := by
    refine Continuous.if_le ?_ continuous_const hw continuous_const ?_
    · fun_prop
    · intro a ha
      rw [cos_sin_1 (hl a) (.inr ha)]
      norm_num
  have h4 : Continuous (fun a => if (J a).1.u + (J a).2.u ≤ 4 then
      (1-(rotate (J a)).1,rotate (J a)) else if (J a).1.u + (J a).2.u ≤ 6 then
      (3+(rotate (J a)).1,rotate (J a)) else (4,1,0)) := by
    refine Continuous.if_le ?_ h6 hw continuous_const ?_
    · fun_prop
    · intro a ha
      rw [ite_eq_left (show (J a).1.u+(J a).2.u ≤ 6 by linarith), cos_sin_2 (hl a) ha]
      norm_num
  unfold clip
  refine Continuous.if_le continuous_const h4 hw continuous_const ?_
  intro a ha
  rw [ite_eq_left (show (J a).1.u+(J a).2.u ≤ 4 by linarith), cos_sin_1 (hl a) (.inl ha)]
  norm_num

private theorem onI {c s : ℝ} (unit : c^2+s^2=1) (hs : 0 ≤ s) :
    Turn.Valid (1-c,c,s) := by
  have hb : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
  constructor
  · change 1-c ∈ Icc (0:ℝ) 4
    constructor <;> linarith [hb.1, hb.2]
  · exact unit
  · change 1-c ≤ 2 → c = 1-(1-c) ∧ 0 ≤ s
    exact fun _ => ⟨by ring, hs⟩
  · change 2 ≤ 1-c → c = 1-c-3 ∧ s ≤ 0
    intro h
    have hc : c = -1 := by linarith [hb.1]
    rw [hc] at unit
    exact ⟨by linarith, by nlinarith⟩

private theorem onII {c s : ℝ} (unit : c^2+s^2=1) (hs : s ≤ 0) :
    Turn.Valid (3+c,c,s) := by
  have hb : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
  constructor
  · change 3+c ∈ Icc (0:ℝ) 4
    constructor <;> linarith [hb.1, hb.2]
  · exact unit
  · change 3+c ≤ 2 → c = 1-(3+c) ∧ 0 ≤ s
    intro h
    have hc : c = -1 := by linarith [hb.1]
    rw [hc] at unit
    exact ⟨by linarith, by nlinarith⟩
  · change 2 ≤ 3+c → c = 3+c-3 ∧ s ≤ 0
    exact fun _ => ⟨by ring, hs⟩

theorem clip_valid {j : Joint} (hj : j.Legal) : (clip j).Valid := by
  unfold clip
  split
  · simpa using onI (c:=1) (s:=0) (by norm_num) le_rfl
  next h2 =>
    split
    next h4 =>
      apply onI (rot_norm hj)
      rw [rot]
      exact neg_nonneg.mpr (mid hj.left hj.right (le_of_not_ge h2) h4)
    next h4 =>
      split
      next h6 =>
        apply onII (rot_norm hj)
        rw [rot]
        exact neg_nonpos.mpr (post hj.left hj.right (le_of_not_ge h4) h6)
      · convert onII (c:=1) (s:=0) (by norm_num) le_rfl using 1
        norm_num

/-- Sine coordinates vanish in the first open half-turn only at its endpoints. -/
private theorem spos {q : Turn} (hq : q.Valid) (hu : 0 < q.u) (hv : q.u < 2) : 0 < q.s := by
  obtain ⟨c,s⟩ := hq.first hv.le
  have eq := hq.unit
  rw [c] at eq
  nlinarith [mul_pos hu (show 0 < 2-q.u by linarith)]

/-- Intersections in the perpendicular section of a strip have distances
h·sin(ν)/sin(λ+ν) and h·sin(λ)/sin(λ+ν) on its two incident plates. -/
private theorem blocked {j : Joint} {h ℓ : ℝ} (hj : j.Legal) (hp : 0 < h)
    (hl : h < ℓ) (hc : j.Clear h ℓ) (hw : w j.1 j.2 < 2) :
    |(rotate j).1 - 1| ≤ h/ℓ ∧ |(rotate j).2| ≤ h/ℓ := by
  have hs := spos hj.left hj.lpos.1 (by unfold w at hw; linarith [hj.rpos.1])
  have ht := spos hj.right hj.rpos.1 (by unfold w at hw; linarith [hj.lpos.1])
  have hinv : j.2.s = j.1.c*si j.1 j.2 - j.1.s*co j.1 j.2 := by
    unfold co si
    linear_combination -j.2.s*hj.left.unit
  have hinv' : j.1.s = j.2.c*si j.1 j.2 - j.2.s*co j.1 j.2 := by
    unfold co si
    linear_combination -j.1.s*hj.right.unit
  have hn := norm hj.left hj.right
  have hn1 : co j.1 j.2 < 1 := by
    apply lt_of_le_of_ne (cob hj.left hj.right).2
    intro he
    have hz := cszero hj.left hj.right (.inl he)
    rw [hz,he] at hinv
    linarith
  have hspos : 0 < si j.1 j.2 := by
    have hu := hj.left.first (by unfold w at hw; linarith [hj.rpos.1])
    have hv := hj.right.first (by unfold w at hw; linarith [hj.lpos.1])
    have a : 0 < j.1.c + j.2.c := by unfold w at hw; linarith [hu.1, hv.1]
    have b := mul_pos a (sub_pos.mpr hn1)
    rw [← sip hj.left hj.right] at b
    exact pos_of_mul_pos_left b (add_pos hs ht).le
  have no : ¬(h*j.2.s < ℓ*si j.1 j.2 ∧ h*j.1.s < ℓ*si j.1 j.2) := by
    rintro ⟨hx,hy⟩
    apply hc (h*j.2.s/si j.1 j.2) (h*j.1.s/si j.1 j.2)
      ⟨div_pos (mul_pos hp ht) hspos, (div_lt_iff₀ hspos).mpr hx⟩
      ⟨div_pos (mul_pos hp hs) hspos, (div_lt_iff₀ hspos).mpr hy⟩
    rw [rot]
    dsimp only
    constructor
    · field_simp
      linear_combination hinv
    · field_simp
      ring
  have hf : co j.1 j.2 < 0 := by
    by_contra! hge
    have a := mul_le_mul_of_nonneg_right (cb hj.left).2 hspos.le
    have b := mul_le_mul_of_nonneg_right (cb hj.right).2 hspos.le
    have v : j.2.s ≤ si j.1 j.2 := by linarith [mul_nonneg hs.le hge]
    have v' : j.1.s ≤ si j.1 j.2 := by linarith [mul_nonneg ht.le hge]
    apply no
    exact ⟨(mul_le_mul_of_nonneg_left v hp.le).trans_lt (mul_lt_mul_of_pos_right hl hspos),
      (mul_le_mul_of_nonneg_left v' hp.le).trans_lt (mul_lt_mul_of_pos_right hl hspos)⟩
  have st : si j.1 j.2 ≤ h/ℓ := by
    apply (le_div_iff₀ (hp.trans hl)).mpr
    by_contra! hgt
    apply no
    constructor
    · linarith [mul_le_mul_of_nonneg_left (sb hj.right).2 hp.le]
    · linarith [mul_le_mul_of_nonneg_left (sb hj.left).2 hp.le]
  rw [rot]
  dsimp only
  constructor
  · have a := (cob hj.left hj.right).1
    have b := (sib hj.left hj.right).2
    rw [abs_of_nonpos (by linarith : -co j.1 j.2 - 1 ≤ 0)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hf.le) (show 0 ≤ 1 + co j.1 j.2 by linarith)]
  · simpa [abs_of_pos hspos] using st


private theorem outside {j : Joint} {h ℓ : ℝ} (hj : j.Legal) (hp : 0 < h)
    (hl : h < ℓ) (hc : j.Clear h ℓ) (hw : 6 < w j.1 j.2) :
    |(rotate j).1 - 1| ≤ h/ℓ ∧ |(rotate j).2| ≤ h/ℓ := by
  let k : Joint := (rev j.1,rev j.2)
  have hk : k.Legal := by
    refine ⟨vrev hj.left, vrev hj.right, ?_, ?_⟩
    · change 4-j.1.u ∈ Ioo (0:ℝ) 4
      constructor <;> linarith [hj.lpos.1,hj.lpos.2]
    · change 4-j.2.u ∈ Ioo (0:ℝ) 4
      constructor <;> linarith [hj.rpos.1,hj.rpos.2]
  have c1 : (rotate k).1 = (rotate j).1 := by simp [k, rot]
  have s1 : (rotate k).2 = -(rotate j).2 := by simp [k, rot]
  have he : k.Clear h ℓ := by
    intro x y xs ys xy
    rw [c1,s1] at xy
    refine hc x y xs ys ⟨xy.1,?_⟩
    have := xy.2
    change 0 = h * (-j.1.s) + -(rotate j).2*y at this
    linarith
  have b := blocked hk hp hl he (by dsimp only [k]; rw [wrev]; linarith)
  rwa [c1,s1,abs_neg] at b

theorem clip_error {j : Joint} {h ℓ : ℝ} (hj : j.Legal) (hp : 0 < h)
    (hl : h < ℓ) (hc : j.Clear h ℓ) :
    |(rotate j).1 - (clip j).c| ≤ h/ℓ ∧ |(rotate j).2 - (clip j).s| ≤ h/ℓ := by
  have h0 := (div_pos hp (hp.trans hl)).le
  unfold clip
  split
  next hw =>
    rcases hw.eq_or_lt with he|hst
    · rw [cos_sin_1 hj (.inl he)]
      simpa [Turn.c, Turn.s] using h0
    · simpa [Turn.c,Turn.s] using blocked hj hp hl hc hst
  split
  · simpa [Turn.c,Turn.s] using h0
  split
  · simpa [Turn.c,Turn.s] using h0
  next hw => simpa [Turn.c,Turn.s] using outside hj hp hl hc (lt_of_not_ge hw)

end Phase

/-- Uniform two-hinge approximation as the strip width tends to zero. -/
theorem act_ok {j : Joint} {h ℓ : ℝ} (hj : j.Legal) (hpos : 0 < h)
    (hl : h < ℓ) (hl1 : ℓ ≤ 1) (hc : j.Clear h ℓ) : (act h j).OK (h/ℓ) := by
  obtain ⟨cb,sb⟩ := Phase.clip_error hj hpos hl hc
  have h0 : h ≤ h/ℓ := (le_div_iff₀ (hpos.trans hl)).mpr
    (by simpa using mul_le_mul_of_nonneg_left hl1 hpos.le)
  have ofs (x : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) : |h*x| ≤ h/ℓ := by
    rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le (abs_le.mpr hx)).trans h0
  exact ⟨Phase.clip_valid hj,Phase.rot_norm hj,cb,sb,ofs _ (Phase.cb hj.left),
    ofs _ (Phase.sb hj.left)⟩

theorem act_continuousOn (h : ℝ) (J : ℝ → Joint) (I : Set ℝ)
    (hc : ContinuousOn J I) (hl : ∀ t ∈ I, (J t).Legal) :
    ContinuousOn (fun t => act h (J t)) I := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  let K := I.domRestrict J
  have cont : Continuous K := hc
  change Continuous (fun t : I => act h (K t))
  have hs : Continuous (fun t => clip (K t)) :=
    Phase.clip_cont cont (fun t => hl t t.property)
  unfold act rotate Turn.c Turn.s
  fun_prop

end Prism
