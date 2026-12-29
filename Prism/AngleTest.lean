module

public import Prism.Base
namespace Prism
@[expose] public noncomputable section
namespace AngleTest

def primaryH (x y : ℝ) : Prop :=
  (0 < x ∧ x < 0.031 ∧ 0.03 - 0.005*S^2 < y ∧ y < 0.03 + 0.005*S^2) ∨
  (0.269 < x ∧ x < 0.27 - 0.05*S^2 ∧ 0.01*S^2 < y ∧ y < 0.271)
def primaryV (x y : ℝ) : Prop :=
  (0.001*S < x ∧ x < 0.031 ∧ 0.029 < y ∧ y < 0.03 - 0.005*S^2) ∨
  (0.27 - 0.05*S^2 < x ∧ x < 0.271 ∧ 0 < y ∧ y < 0.271)
def otherH (x y : ℝ) : Prop :=
  (0.00045 < x ∧ x < 0.004 ∧ 0.003 - 0.00002*S^2 < y ∧ y < 0.004) ∨
  (0.010 < x ∧ x < 0.012 - 0.0001*S^2 ∧ 0.002 < y ∧ y < 0.013)
def otherV (x y : ℝ) : Prop :=
  (0.00045 < x ∧ x < 0.004 ∧ 0.0029 < y ∧ y < 0.003 - 0.00004*S^2) ∨
  (0.012 - 0.00005*S^2 < x ∧ x < 0.013 ∧ 0.002 < y ∧ y < 0.013)

/-- At the primary corner the even side has just reached the threshold. -/
theorem first_primary {C R B : ℝ} (hc : 0.999 < C) (hc' : C ≤ 1 - S^2/2)
    (hr : 0 < R) (hr' : R ≤ 1) (hb : S ≤ B) (hb' : B ≤ 1) :
    ∃ a b : ℝ, a*S = b*B ∧ primaryH (b*R) a ∧ primaryV b (a*C) := by
  let b := 0.03*S/B
  have Bp : 0 < B := lt_of_lt_of_le (by norm_num [S]) hb
  have bl : 0.03*S ≤ b := (le_div_iff₀ Bp).mpr (by unfold S; linarith)
  have bu : b ≤ 0.03 := (div_le_iff₀ Bp).mpr (by exact mul_le_mul_of_nonneg_left hb (by norm_num))
  have bp : 0 < b := lt_of_lt_of_le (by norm_num [S]) bl
  refine ⟨0.03, b, (div_mul_cancel₀ _ Bp.ne').symm, Or.inl ?_, Or.inl ?_⟩
  · have := mul_le_mul_of_nonneg_left hr' bp.le
    refine ⟨mul_pos bp hr, by linarith, by norm_num [S], by norm_num [S]⟩
  · unfold S at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem second_primary {C R B : ℝ} (hc : 0.999 < C) (hc' : C ≤ 1 - S^2/2)
    (hr : 0 < R) (hr' : R ≤ 1) (hb : S ≤ B) (hb' : B ≤ 1) :
    ∃ a b : ℝ, a*B = b*S ∧ primaryH (b*C) a ∧ primaryV b (a*R) := by
  let a := 0.27*S/B
  have Bp : 0 < B := lt_of_lt_of_le (by norm_num [S]) hb
  have al : 0.27*S ≤ a := (le_div_iff₀ Bp).mpr (by unfold S; linarith)
  have au : a ≤ 0.27 := (div_le_iff₀ Bp).mpr (by exact mul_le_mul_of_nonneg_left hb (by norm_num))
  have ap : 0 < a := lt_of_lt_of_le (by norm_num [S]) al
  refine ⟨a, 0.27, div_mul_cancel₀ _ Bp.ne', Or.inr ?_, Or.inr ?_⟩
  · unfold S at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have := mul_le_mul_of_nonneg_left hr' ap.le
    refine ⟨by norm_num [S], by norm_num, mul_pos ap hr, by linarith⟩

/-- The non-principal corner, with the vertical-side plate at threshold. -/
theorem first_other {P A : ℝ} (hc : 0.999 < C) (hc' : C ≤ 1) (hp : 0.999 < P)
    (hp' : P ≤ 1 - S^2/50) (ha : S/5 ≤ A) (ha' : A ≤ S) :
    ∃ a b : ℝ, a*A = b*S ∧ otherH (b*C) a ∧ otherV b (a*P) := by
  let b := 0.003*A/S
  have sp : 0 < S := by norm_num [S]
  have bl : 0.0006 ≤ b := (le_div_iff₀ sp).mpr (by linarith)
  have bu : b ≤ 0.003 := (div_le_iff₀ sp).mpr (by exact mul_le_mul_of_nonneg_left ha' (by norm_num))
  have bp : 0 < b := by linarith
  have cu := mul_le_mul_of_nonneg_left hc' bp.le
  have cl := mul_lt_mul_of_pos_left hc bp
  refine ⟨0.003, b, (div_mul_cancel₀ _ sp.ne').symm, Or.inl ?_, Or.inl ?_⟩
  · exact ⟨by linarith, by linarith, by norm_num [S], by norm_num⟩
  · unfold S at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem second_other {R B : ℝ} (hc : 0.999 < C) (hc' : C ≤ 1) (hr : 0.999 < R)
    (hr' : R ≤ 1 - S^2/50) (hb : S/5 ≤ B) (hb' : B ≤ S) :
    ∃ a b : ℝ, a*S = b*B ∧ otherH (b*R) a ∧ otherV b (a*C) := by
  let a := 0.012*B/S
  have sp : 0 < S := by norm_num [S]
  have al : 0.0024 ≤ a := (le_div_iff₀ sp).mpr (by linarith)
  have au : a ≤ 0.012 := (div_le_iff₀ sp).mpr (by exact mul_le_mul_of_nonneg_left hb' (by norm_num))
  have ap : 0 < a := by linarith
  have cu := mul_le_mul_of_nonneg_left hc' ap.le
  have cl := mul_lt_mul_of_pos_left hc ap
  refine ⟨a, 0.012, div_mul_cancel₀ _ sp.ne', Or.inr ?_, Or.inr ?_⟩
  · unfold S at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by norm_num [S], by norm_num, by linarith, by linarith⟩

def lowerRoot (vertical : Bool) (x y : ℝ) : Prop :=
  if vertical then 0.003 - 0.0005*S^2 < x ∧ x < 0.004 ∧ 0 < y ∧ y < 0.039*S
  else 0.23 - 0.05*S^2 < x ∧ x < 0.231 ∧ 0 < y ∧ y < 0.001
def lowerTip (vertical : Bool) (x y : ℝ) : Prop :=
  if vertical then 0.002 < x ∧ x < 0.003 - 0.0005*S^2 ∧ 0.001*S < y ∧ y < 0.04*S
  else 0.229 < x ∧ x < 0.23 - 0.05*S^2 ∧ 0.01*S < y ∧ y < 0.03

theorem lower (vert : Bool) {Q H : ℝ} (hc : 0.999 < C) (hc' : C ≤ 1 - S^2/2)
    (hq : 0 < Q) (hq' : Q ≤ 1) (hh : 0.1 ≤ H) (hh' : H ≤ 1) :
    ∃ x y : ℝ, S*x = C*(H*y) ∧ lowerTip vert x y ∧ lowerRoot vert (C*x+S*(H*y)) (Q*y) := by
  let X : ℝ := if vert then 0.003 else 0.23
  have hp : 0 < H := by linarith
  let y := X*S/H
  have hx : 0 < X := by unfold X; split <;> norm_num
  have sp : 0 < S := by norm_num [S]
  have yl : X*S ≤ y := (le_div_iff₀ hp).mpr (by
    simpa using mul_le_mul_of_nonneg_left hh' (mul_pos hx sp).le)
  have yu : y ≤ 10*(X*S) := (div_le_iff₀ hp).mpr (by
    have hmul := mul_le_mul_of_nonneg_left hh (mul_pos hx sp).le
    unfold S at hmul ⊢
    linarith only [hmul])
  have yp : 0 < y := lt_of_lt_of_le (mul_pos hx sp) yl
  have qyl := mul_pos hq yp
  have qyu := mul_le_mul_of_nonneg_right hq' yp.le
  have eq : H*y = X*S := by rw [mul_comm]; exact div_mul_cancel₀ _ hp.ne'
  have ci : C^2 + S^2 = 1 := by
    unfold C
    rw [Real.sq_sqrt (by norm_num [S] : 0 ≤ 1 - S^2)]
    ring
  have eq' : C*(X*C)+S*(H*y)=X := by rw [eq];linear_combination X*ci
  refine ⟨X*C, y, by rw [eq];ring, ?_, ?_⟩
  · cases vert <;> simp only [lowerTip, Bool.false_eq_true, ite_false, ite_true] <;>
      simp only [X, Bool.false_eq_true, ite_false, ite_true, S] at * <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [eq']
    cases vert <;> simp only [lowerRoot, Bool.false_eq_true, ite_false, ite_true] <;>
      simp only [X, Bool.false_eq_true, ite_false, ite_true, S] at * <;>
      exact ⟨by norm_num, by norm_num, qyl, by linarith⟩
end AngleTest
end
end Prism
