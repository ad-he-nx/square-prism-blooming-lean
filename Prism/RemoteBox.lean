module

public import Prism.ForcingCore

/-! The two inspections near the other pair of sides. Coordinates in this
file are actual material coordinates. The estimates allow small rotations
past the clipped angles and a separate translation at each strip. -/

@[expose] public noncomputable section
namespace Prism
open Set Filter Topology AngleTest

/-- Signed vertical separation multiplied by the positive projected scale.
The more distant upper plane may be tilted about either of two axes. -/
def remoteHeight (a : Bool) (p q v : Step) (x y : ℝ) : ℝ :=
  let Z := lo p q x y
  v.c*(Z.Z-v.z) - v.s*(1 - (if a then Z.Y else Z.X) - v.x)

namespace Remote
def startX (a : Bool) : ℝ := if a then 0.25 else 0.31
def endX (a : Bool) : ℝ := if a then 0.25 else 0.70
end Remote

def remoteMark (a : Bool) (p q v : Step) : ℝ :=
  remoteHeight a p q v (Remote.startX a) 0.02

namespace Remote

/-- Closed box of material points inside the lower inspection patch. -/
def test (a : Bool) (x y : ℝ) : Prop :=
  startX a ≤ x ∧ x ≤ endX a ∧ 10*S^2 ≤ y ∧ y ≤ 0.02

/-- Bounds only on the entries needed for the horizontal projections. -/
structure Window (p q v : Step) : Prop where
  pc : |p.c-1| < 0.001
  ps : |p.s| < 0.001
  px : |p.x| < 0.001
  qc : |q.c-1| < 0.02
  qs : |q.s| < 0.11
  qx : |q.x| < S^2
  qz : |q.z| < 0.001
  vc : |v.c-1| < 2*S^2
  vx : |v.x| < S^2/10

variable {p q v : Step} {a : Bool} {x y : ℝ}

theorem windowOfOK (hp : p.OK (1/10^14)) (hq : q.OK (1/10^14)) (hv : v.OK (1/10^14))
    (hpu : p.t.u ≤ cut) (hvu : v.t.u ≤ cut) (hqu : q.t.u ≤ 1) (hqs : q.t.s ≤ 1/10) :
    Window p q v := by
  obtain ⟨pc,pc',ps,ps'⟩ := smallTurn hp.valid hpu
  obtain ⟨vc,vc',_,_⟩ := smallTurn hv.valid hvu
  obtain ⟨qc,qc',qs⟩ := nearTurn hq.valid hqu hqs
  have ct := cosBounds.1
  have psb := abs_le.mp hp.hs
  have vcb := abs_le.mp hv.hc
  have pcb := abs_le.mp hp.hc
  have qsb := abs_le.mp hq.hs
  have qcb := abs_le.mp hq.hc
  unfold S at ps' ct
  constructor
  · rw [abs_lt]; constructor <;> linarith only [pc,pc',ct,pcb]
  · rw [abs_lt]; constructor <;> linarith only [ps,ps',psb]
  · exact lt_of_le_of_lt hp.hx (by norm_num)
  · rw [abs_lt]; constructor <;> linarith only [qc,qc',qcb]
  · rw [abs_lt]; constructor <;> linarith only [qs,hqs,qsb]
  · exact lt_of_le_of_lt hq.hx (by norm_num [S])
  · exact lt_of_le_of_lt hq.hz (by norm_num)
  · rw [abs_lt]; unfold S; constructor <;> linarith only [vc,vc',ct,vcb]
  · exact lt_of_le_of_lt hv.hx (by norm_num [S])

theorem Window.vpos (h : Window p q v) : 0 < v.c := by
  have hv := abs_lt.mp h.vc
  unfold S at hv
  linarith

theorem Window.horizontal (h : Window p q v) (ht : test a x y) :
    |(lo p q x y).X - x| < 0.004 ∧
    8*S^2 < (lo p q x y).Y ∧ (lo p q x y).Y < 0.021 := by
  obtain ⟨xl,xh,yl,yh⟩ := ht
  have xb : |x| ≤ 1 := by
    cases a <;> simp only [startX, endX, Bool.false_eq_true, ite_false, ite_true] at xl xh <;>
      rw [abs_le] <;> constructor <;> linarith
  have yp : 0 ≤ y := le_trans (by norm_num [S]) yl
  have yi : |q.s*y+q.z| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg yp]
    have hb := mul_le_mul h.qs.le yh yp (by norm_num)
    linarith only [h.qz,hb]
  constructor
  · change |p.c*x + p.s*(q.s*y+q.z)+p.x - x| < 0.004
    rw [show p.c*x+p.s*(q.s*y+q.z)+p.x-x =
        ((p.c-1)*x+p.s*(q.s*y+q.z))+p.x by ring]
    apply lt_of_le_of_lt (abs_add_le _ _)
    have h1 := abs_add_le ((p.c-1)*x) (p.s*(q.s*y+q.z))
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul h.pc.le xb (abs_nonneg _) (by norm_num)
    have h3 := mul_le_mul h.ps.le yi (abs_nonneg _) (by norm_num)
    linarith only [h1,h2,h3,h.px]
  · obtain ⟨cl,ch⟩ := abs_lt.mp h.qc
    obtain ⟨dl,dh⟩ := abs_lt.mp h.qx
    have h1 := mul_le_mul_of_nonneg_right cl.le yp
    have h2 := mul_le_mul_of_nonneg_right ch.le yp
    change 8*S^2 < q.c*y+q.x ∧ q.c*y+q.x < 0.021
    unfold S at yl dl dh ⊢
    constructor <;> linarith only [h1,h2,yl,yh,dl,dh]

/-- Inverse projection normal to the root plane. -/
def inverse (v : Step) (t : ℝ) : ℝ := 1 - (1-t-v.x)/v.c

theorem Window.inverseClose (h : Window p q v) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |inverse v t - t| < 4*S^2 := by
  have hp := h.vpos
  have hv := abs_lt.mp h.vc
  have e : inverse v t - t = ((v.c-1)*(1-t) + v.x) / v.c := by
    unfold inverse
    field_simp
    ring
  have hb : |1-t| ≤ 1 := by rw [abs_le];constructor <;> linarith
  rw [e, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  have h1 := mul_le_mul h.vc.le hb (abs_nonneg _) (by positivity)
  have h2 := h.vx
  unfold S at h1 h2 hv ⊢
  linarith only [h1,h2,hv]

def testX (a : Bool) (v : Step) (t : ℝ) : ℝ := if a then t else inverse v t
def testY (a : Bool) (v : Step) (t : ℝ) : ℝ := if a then inverse v t else t

theorem Window.aligned (h : Window p q v) (ht : test a x y) :
    remoteX a (testX a v (lo p q x y).X) ∧
    0.002*S^2 ≤ testY a v (lo p q x y).Y ∧ testY a v (lo p q x y).Y ≤ 0.025 := by
  obtain ⟨hb,hl,hh⟩ := h.horizontal ht
  obtain ⟨xl,xh,_,_⟩ := ht
  have xi : 0.25 ≤ x ∧ x ≤ 0.70 := by
    cases a <;> simp only [startX, endX, Bool.false_eq_true, ite_false, ite_true] at xl xh <;>
      constructor <;> linarith
  have xb := abs_lt.mp hb
  have xe := abs_lt.mp (h.inverseClose (t := (lo p q x y).X) (by linarith) (by linarith))
  have ye := abs_lt.mp (h.inverseClose (t := (lo p q x y).Y)
    (le_trans (by norm_num [S]) hl.le) (by linarith))
  unfold S at hl xe ye ⊢
  cases a <;> simp only [startX, endX, testX, testY, remoteX, Bool.false_eq_true, ite_false,
    ite_true] at xl xh ⊢ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [xl,xh,xb,xe,ye,hl,hh]

theorem Window.eqFar (h : Window p q v) (he : remoteHeight a p q v x y = 0) :
    lo p q x y = farUp a v (testX a v (lo p q x y).X) (testY a v (lo p q x y).Y) := by
  generalize e : lo p q x y = w
  unfold remoteHeight at he
  rw [e] at he
  have hp := h.vpos
  have inv (t : ℝ) : 1-(v.c*(1-inverse v t)+v.x)=t := by
    unfold inverse
    rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
    ring
  have ma : w.Z = v.s*(1-inverse v (if a then w.Y else w.X))+v.z := by
    unfold inverse
    rw [sub_sub_cancel]
    field_simp
    linarith only [he]
  cases a <;> simp only [testX, testY, farUp, Bool.false_eq_true, ite_false, ite_true, inv] at ma ⊢ <;>
    rw [← ma] <;> rfl

theorem Window.nonzero {D : Tiles} {i : Side} {r : Step} (h : Window p q v)
    (hd : Patches D) (hs : Safe D i a p q r v) (ht : test a x y) :
    remoteHeight a p q v x y ≠ 0 := by
  obtain ⟨xu,yu,yu'⟩ := h.aligned ht
  have hl : lAt D i x y := by
    obtain ⟨xl,xh,yl,yh⟩ := ht
    apply hd.remoteL i a
    · cases a <;> simp only [remoteX, startX, endX, Bool.false_eq_true, ite_false, ite_true] at xl xh ⊢ <;>
        constructor <;> linarith
    · unfold S at yl ⊢
      linarith
    · linarith
  exact fun he => hs.lf _ _ _ _ hl (hd.remoteU i a _ _ xu yu yu') (h.eqFar he)

end Remote
end Prism
