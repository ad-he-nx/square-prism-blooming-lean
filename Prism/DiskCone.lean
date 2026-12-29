module

public import Prism.DiskCircle

/-! Radial extension by the compact cone quotient. All directions at
radius zero are identified and there are no other identifications. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Function Metric

def polar (w : U × Rim) : K :=
  ⟨(w.1.val : ℂ)*w.2.val,by
    rw [mem_closedBall_zero_iff,norm_mul,norm_rim,mul_one,Complex.norm_of_nonneg w.1.property.1]
    exact w.1.property.2⟩

theorem polar_norm (w : U × Rim) : ‖(polar w).val‖ = w.1.val := by
  change ‖(w.1.val : ℂ)*w.2.val‖ = _
  rw [norm_mul,norm_rim,mul_one,Complex.norm_of_nonneg w.1.property.1]

theorem polar_cont : Continuous polar := by unfold polar; fun_prop

theorem polar_in (z : Rim) : (polar (1,z)).val = z.val := by
  change ((1:ℝ):ℂ)*z.val = z.val
  simp

theorem polar_surj : Surjective polar := by
  intro w
  by_cases hz : w.val = 0
  · have h1 : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
    refine ⟨(0,⟨1,h1⟩),Subtype.ext ?_⟩
    change ((0:ℝ):ℂ)*1 = w.val
    simp [hz]
  let r : U := ⟨‖w.val‖,norm_nonneg _,norm_disk w⟩
  have hn : ‖w.val‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hr : (r.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hd : w.val/(r.val:ℂ) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_of_nonneg r.property.1]
    exact div_self hn
  refine ⟨(r,⟨_,hd⟩),Subtype.ext ?_⟩
  change (r.val:ℂ)*(w.val/(r.val:ℂ)) = _
  exact mul_div_cancel₀ _ hr

theorem polar_equal (a b : U × Rim) :
    polar a = polar b ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  rcases a with ⟨r,z⟩
  rcases b with ⟨s,w⟩
  change polar (r,z) = polar (s,w) ↔ r = s ∧ (r = 0 ∨ z = w)
  constructor
  · intro he
    have hr : r = s := Subtype.ext ((polar_norm (r,z)).symm.trans
      ((congrArg (fun x : K => ‖x.val‖) he).trans (polar_norm (s,w))))
    subst s
    refine ⟨rfl,or_iff_not_imp_left.mpr ?_⟩
    intro hn
    have hu : (r.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun e => hn (Subtype.ext e))
    exact Subtype.ext (mul_left_cancel₀ hu (congrArg Subtype.val he))
  · rintro ⟨rfl,rfl|rfl⟩
    · apply Subtype.ext
      change ((0:ℝ):ℂ)*z.val = ((0:ℝ):ℂ)*w.val
      simp
    · rfl

theorem radial (e : Rim ≃ₜ Rim) : ∃ k : K ≃ₜ K,
    (∀ x : K, ‖(k x).val‖ = ‖x.val‖) ∧ ∀ z : Rim, k (polar (1,z)) = polar (1,e z) := by
  let v : U × Rim ≃ₜ U × Rim := (Homeomorph.refl U).prodCongr e
  have same : ∀ a b, polar a = polar b ↔ (polar ∘ v) a = (polar ∘ v) b := by
    intro a b
    change polar a = polar b ↔ polar (v a) = polar (v b)
    rw [polar_equal,polar_equal]
    change _ ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ e a.2 = e b.2)
    rw [e.injective.eq_iff]
  obtain ⟨k,hk⟩ := descend polar_cont (polar_cont.comp v.continuous) polar_surj
    (polar_surj.comp v.surjective) same
  refine ⟨k,?_,fun z => hk (1,z)⟩
  intro x
  obtain ⟨w,rfl⟩ := polar_surj x
  rw [hk,comp_apply,polar_norm,polar_norm]
  rfl

theorem disk_match {f g : U → K} (hf : Continuous f) (hi : Injective f) (hF : ∀ t, ‖(f t).val‖ = 1)
    (hg : Continuous g) (hj : Injective g) (hG : ∀ t, ‖(g t).val‖ = 1) :
    ∃ k : K ≃ₜ K, (∀ x : K, ‖(k x).val‖ = ‖x.val‖) ∧ ∀ t, k (f t) = g t := by
  let F : U → Rim := fun t => ⟨(f t).val,mem_sphere_zero_iff_norm.mpr (hF t)⟩
  let G : U → Rim := fun t => ⟨(g t).val,mem_sphere_zero_iff_norm.mpr (hG t)⟩
  have cF : Continuous F := (continuous_subtypeVal.comp hf).subtype_mk _
  have cG : Continuous G := (continuous_subtypeVal.comp hg).subtype_mk _
  have iF : Injective F := fun _ _ h => hi (Subtype.ext (congrArg (fun z : Rim => z.val) h))
  have iG : Injective G := fun _ _ h => hj (Subtype.ext (congrArg (fun z : Rim => z.val) h))
  obtain ⟨e,he⟩ := circle_match cF iF cG iG
  obtain ⟨k,hk,hz⟩ := radial e
  refine ⟨k,hk,?_⟩
  intro t
  have eq : polar (1,F t) = f t := Subtype.ext (polar_in (F t))
  rw [← eq,hz,he]
  exact Subtype.ext (polar_in (G t))

end Prism.Disk
