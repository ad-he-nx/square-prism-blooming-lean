module

public import Prism.DiskModel

/-! Angular coordinates on the circle, with the branch cut placed at a
specified point. An injective arc starting there approaches its other
endpoint from just one side in this coordinate. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Topology Metric Function Real
open scoped Real

def coord (p z : Rim) := Complex.arg (z.val / (-p.val))

def turn (p : Rim) (r : ℝ) : Rim :=
  ⟨Complex.exp (r*Complex.I) * (-p.val),by
    rw [mem_sphere_zero_iff_norm,norm_mul,Complex.norm_exp_ofReal_mul_I,norm_neg,norm_rim,one_mul]⟩

theorem turn_cont (p : Rim) : Continuous (turn p) := by
  unfold turn
  fun_prop

theorem turn_coord (p z : Rim) : turn p (coord p z) = z := by
  have hn : ‖z.val / (-p.val)‖ = 1 := by rw [norm_div,norm_neg,norm_rim,norm_rim,div_one]
  have he := Complex.norm_mul_exp_arg_mul_I (z.val / (-p.val))
  rw [hn,Complex.ofReal_one,one_mul] at he
  apply Subtype.ext
  change Complex.exp (coord p z * Complex.I) * (-p.val) = z.val
  rw [coord,he,div_mul_cancel₀ _ (neg_ne_zero.mpr (rim_ne p))]

theorem coord_inj (p : Rim) : Injective (coord p) :=
  LeftInverse.injective (turn_coord p)

theorem coord_self (p : Rim) : coord p p = π := by
  rw [coord,div_neg,div_self (rim_ne p),Complex.arg_neg_one]

theorem turn_pos (p : Rim) : turn p π = p := by
  rw [← coord_self p,turn_coord]

theorem turn_neg (p : Rim) : turn p (-π) = p := by
  apply Subtype.ext
  change Complex.exp (((-π : ℝ) : ℂ)*Complex.I)*(-p.val) = p.val
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I,neg_one_mul,neg_neg]

theorem coord_turn {r : ℝ} (p : Rim) (h : r ∈ Ioo (-π) π) : coord p (turn p r) = r := by
  change Complex.arg (Complex.exp (r*Complex.I) * (-p.val) / (-p.val)) = r
  rw [mul_div_cancel_right₀ _ (neg_ne_zero.mpr (rim_ne p)),Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I (θ := r) ⟨h.1,h.2.le⟩

theorem coord_range {p z : Rim} (hne : z ≠ p) : coord p z ∈ Ioo (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (by
    intro he
    exact hne (coord_inj p (he.trans (coord_self p).symm)) )⟩

theorem coord_cont {p z : Rim} (hne : z ≠ p) : ContinuousAt (coord p) z := by
  have h : z.val / (-p.val) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨(coord_range hne).2.ne,
      div_ne_zero (rim_ne z) (neg_ne_zero.mpr (rim_ne p))⟩
  have hc : Continuous (fun w : Rim => w.val / (-p.val)) := by fun_prop
  exact (Complex.continuousAt_arg h).comp (f := fun w : Rim => w.val / (-p.val)) hc.continuousAt

theorem coordinate_side {f : U → Rim} (hf : Continuous f) (hi : Injective f) :
    (∀ t ∈ Ioo (0:U) 1, coord (f 0) (f t) < coord (f 0) (f 1)) ∨
    (∀ t ∈ Ioo (0:U) 1, coord (f 0) (f 1) < coord (f 0) (f t)) := by
  let g := coord (f 0) ∘ f
  have hg : ContinuousOn g (Ioo (0:U) 1) := by
    intro t ht
    exact ((coord_cont (hi.ne ht.1.ne')).comp hf.continuousAt).continuousWithinAt
  have ig : Injective g := (coord_inj _).comp hi
  by_contra! h
  obtain ⟨⟨t,ht,ht'⟩,s,hs,hs'⟩ := h
  obtain ⟨u,hu,eq⟩ := isPreconnected_Ioo.intermediate_value hs ht hg
    (show g 1 ∈ Icc (g s) (g t) from ⟨hs',ht'⟩)
  exact hu.2.ne (ig eq)

end Prism.Disk
