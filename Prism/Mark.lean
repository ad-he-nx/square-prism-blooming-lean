module

public import Prism.Barrier
public import Prism.ForcingCore

/-! Estimates at the comparison point for the whole interval on which the
first turn of the selected branch is small. We retain the displacement of
each real strip in the height calculation, including at a limiting equality. -/

@[expose] public noncomputable section
namespace Prism
open Set Phase

namespace Phase
open AngleTest

abbrev eps : ℝ := 0.00000000000001
abbrev x₀ : ℝ := 13/100
abbrev y₀ : ℝ := (13/100)*mu
def vy (p q r : Step) := (lo p q x₀ y₀).Y - r.x
def vz (p q r : Step) := (lo p q x₀ y₀).Z - r.z

theorem unit_c {p : Step} (ok : p.OK eps) : |p.c| ≤ 1 :=
  abs_le.mpr (by constructor <;> nlinarith [ok.unit, sq_nonneg p.s])

theorem unit_s {p : Step} (ok : p.OK eps) : |p.s| ≤ 1 :=
  abs_le.mpr (by constructor <;> nlinarith [ok.unit, sq_nonneg p.c])

theorem prod_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem approx {a b A B e : ℝ} (ha : |a| ≤ 1) (hb : |B| ≤ 1)
    (ea : |a-A| ≤ eps) (eb : |b-B| ≤ e) : |a*b-A*B| ≤ e+eps := by
  rw [show a*b-A*B = a*(b-B)+(a-A)*B by ring]
  exact (abs_add_le _ _).trans (by
    simpa only [one_mul,mul_one] using add_le_add (prod_bound ha eb) (prod_bound ea hb))

theorem approx_trig {p : Step} (hp : p.OK eps) (hcut : p.t.u ≤ cut) :
    |p.c - 1| ≤ 0.000001 ∧ |p.s| ≤ 0.000011 := by
  obtain ⟨hl,hh,hs,hs'⟩ := smallTurn hp.valid hcut
  obtain ⟨a,b⟩ := abs_le.mp hp.hc
  obtain ⟨e,f⟩ := abs_le.mp hp.hs
  have g := cosBounds.1
  unfold eps S at *
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem ybound {q : Turn} (hq : q.Valid) :
    |q.c*y₀| ≤ 0.005 ∧ |q.s*y₀| ≤ 0.005 := by
  have e : |y₀| ≤ 0.005 := by norm_num [y₀,mu]
  exact ⟨by simpa using prod_bound (abs_le.mpr (cb hq)) e,
    by simpa using prod_bound (abs_le.mpr (sb hq)) e⟩

theorem quickY {p q r : Step} (hq : q.OK eps) (hr : r.OK eps) :
    |vy p q r - q.t.c*y₀| ≤ 0.000001 := by
  change |q.c*y₀ + q.x - r.x - q.t.c*y₀| ≤ _
  obtain ⟨a,b⟩ := abs_le.mp hq.hc
  obtain ⟨c,d⟩ := abs_le.mp hq.hx
  obtain ⟨e,f⟩ := abs_le.mp hr.hx
  unfold eps y₀ mu at *
  apply abs_le.mpr
  constructor <;> linarith

theorem quickZ {p q r : Step} (hp : p.OK eps) (hq : q.OK eps)
    (hr : r.OK eps) (hcut : p.t.u ≤ cut) :
    |vz p q r - -(q.t.s*y₀)| ≤ 0.00001 := by
  obtain ⟨hc,hs⟩ := approx_trig hp hcut
  have e : |(q.s*y₀+q.z)-q.t.s*y₀| ≤ 0.000001 := by
    obtain ⟨a,b⟩ := abs_le.mp hq.hs
    obtain ⟨c,d⟩ := abs_le.mp hq.hz
    unfold eps y₀ mu at *
    apply abs_le.mpr
    constructor <;> linarith
  have d := prod_bound (unit_c hp) e
  have f := prod_bound hc (ybound hq.valid).2
  obtain ⟨d₁,d₂⟩ := abs_le.mp d
  obtain ⟨f₁,f₂⟩ := abs_le.mp f
  obtain ⟨s₁,s₂⟩ := abs_le.mp hs
  obtain ⟨a₁,a₂⟩ := abs_le.mp hp.hz
  obtain ⟨b₁,b₂⟩ := abs_le.mp hr.hz
  change |p.s*x₀ - p.c*(q.s*y₀+q.z) + p.z - r.z - -(q.t.s*y₀)| ≤ _
  unfold eps x₀ at *
  apply abs_le.mpr
  constructor <;> linarith only [d₁,d₂,f₁,f₂,s₁,s₂,a₁,a₂,b₁,b₂]

theorem quickX {p q : Step} (hp : p.OK eps) (hq : q.OK eps) (hcut : p.t.u ≤ cut) :
    |(lo p q x₀ y₀).X-x₀| < 1/100 := by
  obtain ⟨hc,hs⟩ := approx_trig hp hcut
  have hh : |q.s*y₀+q.z| ≤ 1 := by
    have e := prod_bound (unit_s hq) (show |y₀| ≤ 0.005 by norm_num [y₀,mu])
    have b := hq.hz
    apply (abs_add_le _ _).trans
    exact (add_le_add e b).trans (by norm_num [eps])
  obtain ⟨d₁,d₂⟩ := abs_le.mp (prod_bound hs hh)
  obtain ⟨a₁,a₂⟩ := abs_le.mp hc
  obtain ⟨b₁,b₂⟩ := abs_le.mp hp.hx
  change |p.c*x₀+p.s*(q.s*y₀+q.z)+p.x-x₀| < _
  unfold eps x₀ at *
  apply abs_lt.mpr
  constructor <;> linarith only [a₁,a₂,b₁,b₂,d₁,d₂]

theorem quickYZ {p q r : Step} (hp : p.OK eps) (hq : q.OK eps)
    (hr : r.OK eps) (hcut : p.t.u ≤ cut) :
    |across r (lo p q x₀ y₀)-y₀*co q.t r.t| < y₀/10 ∧
    |mark p q r + y₀*si q.t r.t| < y₀/10 := by
  have yy := quickY (p:=p) hq hr
  have zz := quickZ hp hq hr hcut
  have hh : |q.t.c*y₀| ≤ 1 := le_trans (ybound hq.valid).1 (by norm_num)
  have hk : |-(q.t.s*y₀)| ≤ 1 := by
    rw [abs_neg]
    exact le_trans (ybound hq.valid).2 (by norm_num)
  constructor
  · have a := approx (unit_c hr) hh hr.hc yy
    have b := approx (unit_s hr) hk hr.hs zz
    change |r.c*vy p q r + r.s*vz p q r - y₀*co q.t r.t| < y₀/10
    rw [show r.c*vy p q r + r.s*vz p q r - y₀*co q.t r.t =
      (r.c*vy p q r - r.t.c*(q.t.c*y₀)) + (r.s*vz p q r - r.t.s*(-(q.t.s*y₀))) by
        unfold co; ring]
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add a b)) (by norm_num [eps,y₀,mu])
  · have a := approx (unit_c hr) hk hr.hc zz
    have b := approx (unit_s hr) hh hr.hs yy
    change |r.c*vz p q r - r.s*vy p q r + y₀*si q.t r.t| < y₀/10
    rw [show r.c*vz p q r - r.s*vy p q r + y₀*si q.t r.t =
      (r.c*vz p q r - r.t.c*(-(q.t.s*y₀))) - (r.s*vy p q r-r.t.s*(q.t.c*y₀)) by
        unfold si; ring]
    exact lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add a b)) (by norm_num [eps,y₀,mu])

theorem band_sign {p q r : Step} (hp : p.OK eps) (hq : q.OK eps)
    (hr : r.OK eps) (hcut : p.t.u ≤ cut)
    (hl : 1/4 ≤ co q.t r.t) (hu : co q.t r.t ≤ 1/2) :
    mark p q r * si q.t r.t < 0 := by
  have hh := norm hq.valid hr.valid
  obtain ⟨a,b⟩ := abs_lt.mp (quickYZ hp hq hr hcut).2
  have sq : 1/4 < si q.t r.t ^ 2 := by nlinarith only [hh,hl,hu]
  unfold y₀ mu at a b
  rcases le_total (si q.t r.t) 0 with h|h
  · have f : si q.t r.t < -1/2 := by nlinarith only [sq,h]
    exact mul_neg_of_pos_of_neg (by linarith only [a,f]) (by linarith only [f])
  · have f : 1/2 < si q.t r.t := by nlinarith only [sq,h]
    exact mul_neg_of_neg_of_pos (by linarith only [b,f]) (by linarith only [f])

end Phase

theorem phase_bounds {p q r : Step} (pOK : p.OK 0.00000000000001) (qOK : q.OK 0.00000000000001)
    (rOK : r.OK 0.00000000000001) (hcut : p.t.u ≤ cut) :
    |across r (lo p q (13/100) ((13/100)*mu)) - (13/100)*mu * (q.t.c*r.t.c - q.t.s*r.t.s)| < (13/100)*mu/10 ∧
    |(lo p q (13/100) ((13/100)*mu)).X - 13/100| < 1/100 :=
  ⟨(quickYZ pOK qOK rOK hcut).1,quickX pOK qOK hcut⟩

end Prism
