module

public import Prism.Quarter

/-! A transverse intersection is carried by an interior ray on both panels. -/
@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

variable {ι : Type} {l : Filter ι} {p q r v : ι → Step}
    {P Q R : Turn} {D : Tiles} {i : Side} {a : Bool}

def slope (p q r : Step) : ℝ := -p.c*q.s*r.c - r.s*q.c
def rootY (p q r : Step) (x : ℝ) : ℝ := -height r (lo p q x 0) / slope p q r
def xFac (Q : Turn) (m : ℝ) : ℝ := C+S*(Q.s*m)
def bFac (Q R : Turn) (m : ℝ) : ℝ := R.c*(Q.c*m)+R.s*(S-C*(Q.s*m))

theorem linearZ (p q r : Step) (x y : ℝ) :
    height r (lo p q x y) = height r (lo p q x 0)+slope p q r*y := by
  simp only [height,lo,slope,Pt.Y,Pt.Z]; ring

theorem rootZ (p q r : Step) (x : ℝ) (h : 0 < slope p q r) :
    height r (lo p q x (rootY p q r x)) = 0 := by
  rw [linearZ,rootY,mul_div_cancel₀ _ h.ne',add_neg_cancel]

theorem xBounds (v : Q.Valid) {m : ℝ} (hm : 0 < m) (hm' : m ≤ mu) :
    0.998 < xFac Q m ∧ xFac Q m < 1.001 := by
  have h1 := mul_le_mul_of_nonneg_right (turnBound v).1 hm.le
  have h2 := mul_le_mul_of_nonneg_right (turnBound v).2 hm.le
  unfold mu at hm'
  unfold xFac S; constructor <;> linarith [cLo,cHi]

theorem bBounds (vq : Q.Valid) (vr : R.Valid) (qc : Q.c < 0) (rc : R.c < 0)
    {m : ℝ} (hm : 0 < m) (he : R.c*(S-C*Q.s*m) - R.s*Q.c*m = 0) :
    0 < bFac Q R m ∧ bFac Q R m ≤ S+2*m ∧ S-m ≤ bFac Q R m := by
  have eq : R.c*bFac Q R m = Q.c*m := by
    unfold bFac
    linear_combination Q.c*m*vr.unit + R.s*he
  have eq' : R.s*bFac Q R m = S-C*Q.s*m := by
    unfold bFac
    linear_combination (S-C*Q.s*m)*vr.unit - R.c*he
  have bp : 0 < bFac Q R m := by
    by_contra! h
    have := mul_nonneg_of_nonpos_of_nonpos rc.le h
    rw [eq] at this
    exact not_lt_of_ge this (mul_neg_of_neg_of_pos qc hm)
  have qc' : -1 ≤ Q.c := by nlinarith [vq.unit,sq_nonneg Q.s]
  have rc' : -1 ≤ R.c := by nlinarith [vr.unit,sq_nonneg R.s]
  have h1 : -m ≤ C*Q.s*m := by
    have h := mul_le_mul_of_nonneg_left (turnBound vq).1 (show 0 ≤ C by linarith [cLo])
    have h' : -1 ≤ C*Q.s := by linarith [cHi]
    simpa using mul_le_mul_of_nonneg_right h' hm.le
  have h2 : C*Q.s*m ≤ m := by
    have h := mul_le_mul_of_nonneg_left (turnBound vq).2 (show 0 ≤ C by linarith [cLo])
    have h' : C*Q.s ≤ 1 := by linarith [cHi]
    simpa using mul_le_mul_of_nonneg_right h' hm.le
  have h3 : R.c*(Q.c*m) ≤ m := by
    have ht := mul_le_mul_of_nonneg_right qc' hm.le
    have hu := mul_le_mul_of_nonpos_right rc' (mul_neg_of_neg_of_pos qc hm).le
    linarith
  have h4 : R.s*(S-C*Q.s*m) ≤ S+m := by
    have ht := mul_le_mul_of_nonneg_left (turnBound vr).2 sPos.le
    have hu : -m ≤ R.s*(C*Q.s*m) := by
      by_cases hh : 0 ≤ C*Q.s*m
      · linarith [mul_le_mul_of_nonneg_right (turnBound vr).1 hh]
      · linarith [mul_le_mul_of_nonpos_right (turnBound vr).2 (le_of_not_ge hh)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right (turnBound vr).2 bp.le
  refine ⟨bp,?_,by linarith⟩
  unfold bFac; linarith

variable (s : Setting D i a l p q r v P Q R)
include s

theorem doRay (qc : Q.c < 0) (rc : R.c < 0)
    (hz : 0 ≤ mark (pureStep P) (pureStep Q) (pureStep R)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ mu ∧ 0 < slope (pureStep P) (pureStep Q) (pureStep R) ∧
      (∀ x, rootY (pureStep P) (pureStep Q) (pureStep R) x = x*m) ∧
      0 < bFac Q R m ∧ bFac Q R m ≤ S+2*m ∧ S-m ≤ bFac Q R m := by
  let A := slope (pureStep P) (pureStep Q) (pureStep R)
  have hn := mul_neg_of_neg_of_pos rc sPos
  have hz0 : ∀ x, height (pureStep R) (lo (pureStep P) (pureStep Q) x 0) = R.c*S*x := by
    intro x; simp [height,lo,Pt.Y,Pt.Z,pureStep,Step.c,Step.s,Step.x,Step.z,s.ps]; ring
  unfold mark at hz
  rw [linearZ,hz0] at hz
  change 0 ≤ _ + A*_ at hz
  have hn' : 0 < A := by unfold mu at hz; linarith
  let m := -(R.c*S)/A
  have hm : 0 < m := div_pos (neg_pos.mpr hn) hn'
  have hm' : m ≤ mu := (div_le_iff₀ hn').mpr (by unfold mu at *; linarith only [hz])
  have he : m*A = -(R.c*S) := div_mul_cancel₀ _ hn'.ne'
  refine ⟨m,hm,hm',hn',?_,bBounds s.vq s.vr qc rc hm ?_⟩
  · intro x
    unfold rootY; rw [hz0]
    apply (div_eq_iff hn'.ne').mpr
    rw [mul_assoc x,he]; ring
  · unfold A slope at he
    change m * (-P.c*Q.s*R.c-R.s*Q.c) = _ at he
    rw [s.pc] at he; linarith

theorem rayLimits {m : ℝ} (x : ℝ)
    (ha : 0 < slope (pureStep P) (pureStep Q) (pureStep R))
    (hroot : rootY (pureStep P) (pureStep Q) (pureStep R) x = x*m) :
    let y := fun n => rootY (p n) (q n) (r n) x
    let T := fun n => lo (p n) (q n) x (y n)
    Tendsto y l (𝓝 (x*m)) ∧ Tendsto (fun n => (T n).X) l (𝓝 (x*xFac Q m)) ∧
    Tendsto (fun n => across (r n) (T n)) l (𝓝 (x*bFac Q R m)) ∧
    ∀ᶠ n in l, height (r n) (T n) = 0 := by
  dsimp only
  have lim : Tendsto (fun n => slope (p n) (q n) (r n)) l
      (𝓝 (slope (pureStep P) (pureStep Q) (pureStep R))) :=
    ((((stepLimits s.hp).1.neg.mul (stepLimits s.hq).2.1).mul (stepLimits s.hr).1).sub
      ((stepLimits s.hr).2.1.mul (stepLimits s.hq).1))
  have hy : Tendsto (fun n => rootY (p n) (q n) (r n) x) l (𝓝 (x*m)) := by
    rw [← hroot]
    exact (zLim s.hr (loLim s.hp s.hq x tendsto_const_nhds)).neg.div lim ha.ne'
  have ht := loLim s.hp s.hq x hy
  refine ⟨hy,?_,?_,?_⟩
  · have h : (lo (pureStep P) (pureStep Q) x (x*m)).X = x*xFac Q m := by
      simp only [lo,Pt.X,pureStep,Step.c,Step.s,Step.x,Step.z,s.pc,s.ps,xFac]; ring
    rw [← h]; exact ht.fst_nhds
  · have h : across (pureStep R) (lo (pureStep P) (pureStep Q) x (x*m)) = x*bFac Q R m := by
      simp only [across,lo,Pt.Y,Pt.Z,pureStep,Step.c,Step.s,Step.x,Step.z,s.pc,s.ps,bFac]; ring
    rw [← h]; exact bLim s.hr ht
  filter_upwards [lim.eventually_const_lt ha] with n hn
  exact rootZ _ _ _ _ hn

end Prism.Endgame
