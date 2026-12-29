module

public import Prism.DiskAngle

/-! Completing a prescribed injective arc on the unit circle. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Function
open scoped Real

def blend (a b : ℝ) (t : U) : ℝ := a + (b-a)*t.val

theorem blend_cont (a b : ℝ) : Continuous (blend a b) := by unfold blend; fun_prop

theorem blend_zero (a b : ℝ) : blend a b 0 = a := by
  change a+(b-a)*0 = a
  ring

theorem blend_one (a b : ℝ) : blend a b 1 = b := by
  change a+(b-a)*1 = b
  ring

theorem blend_inj {a b : ℝ} (hab : a ≠ b) : Injective (blend a b) := by
  intro t s he
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel he))

theorem blend_range {a b : ℝ} (ha : a ∈ Icc (-π) π) (hb : b ∈ Ioo (-π) π)
    {t : U} (ht : t ≠ 0) : blend a b t ∈ Ioo (-π) π := by
  have ht' : 0 < t.val := unitInterval.pos_iff_ne_zero.mpr ht
  have hu := sub_nonneg.mpr t.property.2
  unfold blend
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ha.1) hu, mul_pos (sub_pos.mpr hb.1) ht']
  · linarith only [mul_nonneg (sub_nonneg.mpr ha.2) hu, mul_pos (sub_pos.mpr hb.2) ht']

private theorem other_side {f : U → Rim} (hf : Continuous f) (hi : Injective f) :
    let p := f 0; let b := coord p (f 1)
    ∃ a : ℝ, a ∈ Icc (-π) π ∧ a ≠ b ∧ turn p a = p ∧
      ∀ t ∈ Ioo (0:U) 1, ∀ s : U, coord p (f t) ≠ blend a b s := by
  intro p b
  have hb : b ∈ Ioo (-π) π := coord_range (hi.ne one_ne_zero)
  have hp := Real.pi_pos
  rcases coordinate_side hf hi with h|h
  · refine ⟨π,⟨by linarith,le_rfl⟩,hb.2.ne',turn_pos p,?_⟩
    intro t ht s
    apply ne_of_lt
    apply (h t ht).trans_le
    change b ≤ blend π b s
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr s.property.2)]
  · refine ⟨-π,⟨le_rfl,by linarith⟩,hb.1.ne,turn_neg p,?_⟩
    intro t ht s
    apply ne_of_gt
    apply lt_of_le_of_lt _ (h t ht)
    change blend (-π) b s ≤ b
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1.le) (sub_nonneg.mpr s.property.2)]

def endpoints (t s : U) := (t = 0 ∧ s = 0) ∨ (t = 1 ∧ s = 1)

structure Companion (f g : U → Rim) : Prop where
  cont : Continuous g
  inj : Injective g
  zero : g 0 = f 0
  one : g 1 = f 1
  meet : ∀ t s, f t = g s ↔ endpoints t s

theorem companion {f : U → Rim} (hf : Continuous f) (hi : Injective f) :
    ∃ g, Companion f g := by
  let p := f 0
  let b := coord p (f 1)
  have hb : b ∈ Ioo (-π) π := coord_range (hi.ne one_ne_zero)
  obtain ⟨a,ha,hab,hap,sep⟩ := other_side hf hi
  let g := turn p ∘ blend a b
  have h0 : g 0 = p := by simp only [g,comp_apply,blend_zero,p,hap]
  have h1 : g 1 = f 1 := by simp only [g,comp_apply,blend_one,b,turn_coord]
  have angle : ∀ {s}, s ≠ 0 → coord p (g s) = blend a b s :=
    fun {s} hs => coord_turn p (blend_range ha hb hs)
  have nz : ∀ {s}, s ≠ 0 → g s ≠ p := by
    intro s hs he
    have hc := angle hs
    rw [he,coord_self] at hc
    exact (blend_range ha hb hs).2.ne' hc
  have hg : Injective g := by
    intro t s he
    by_cases ht : t = 0
    · subst t
      by_contra hn
      exact nz (Ne.symm hn) (he.symm.trans h0)
    by_cases hs : s = 0
    · subst s
      exact (nz ht (he.trans h0)).elim
    exact blend_inj hab ((angle ht).symm.trans ((congrArg (coord p) he).trans (angle hs)))
  refine ⟨g,(turn_cont p).comp (blend_cont a b),hg,h0,h1,?_⟩
  intro t s
  constructor
  · intro he
    by_cases ht : t = 0
    · subst t
      exact Or.inl ⟨rfl,hg (he.symm.trans h0.symm)⟩
    by_cases ht' : t = 1
    · subst t
      exact Or.inr ⟨rfl,hg (he.symm.trans h1.symm)⟩
    have hs : s ≠ 0 := by
      intro e
      subst s
      exact ht (hi (he.trans h0))
    have htI : t ∈ Ioo (0:U) 1 := ⟨unitInterval.pos_iff_ne_zero.mpr ht,
      lt_of_le_of_ne (show t ≤ (1:U) from t.property.2) ht'⟩
    exact (sep t htI s ((congrArg (coord p) he).trans (angle hs))).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h0.symm
    · exact h1.symm

end Prism.Disk
