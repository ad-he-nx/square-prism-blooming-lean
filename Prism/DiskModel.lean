module

public import Prism.DiskBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.UnitInterval

/-! Compact parameter spaces with the same identifications give homeomorphic
images. We use this principle on two arcs, on a cone, and on two half-squares. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Topology Metric Function

abbrev U := ↥unitInterval
abbrev A := ↥Sq
abbrev K := ↥(closedBall (0 : ℂ) 1)
abbrev Rim := ↥(sphere (0 : ℂ) 1)

theorem descend {T X Y : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace T] [T2Space X] [T2Space Y] {f : T → X} {g : T → Y}
    (cf : Continuous f) (cg : Continuous g) (sf : Surjective f) (sg : Surjective g)
    (same : ∀ a b, f a = f b ↔ g a = g b) : ∃ e : X ≃ₜ Y, ∀ t, e (f t) = g t := by
  let k := g ∘ surjInv sf
  have keq : ∀ t, k (f t) = g t := fun t => (same _ _).mp (surjInv_eq sf (f t))
  have kc : Continuous k := (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr (by
    rw [show k ∘ f = g from funext keq]
    exact cg)
  have ki : Injective k := by
    intro x y he
    obtain ⟨a,rfl⟩ := sf x
    obtain ⟨b,rfl⟩ := sf y
    rw [keq,keq] at he
    exact (same a b).mpr he
  have ks : Surjective k := by
    intro y
    obtain ⟨b,rfl⟩ := sg y
    exact ⟨_,keq b⟩
  have : CompactSpace X := isCompact_univ_iff.mp (by
    simpa [sf.range_eq] using isCompact_univ.image cf)
  exact ⟨(Equiv.ofBijective k ⟨ki,ks⟩).toHomeomorphOfContinuousClosed kc kc.isClosedMap,keq⟩

theorem norm_rim (z : Rim) : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property

theorem rim_ne (z : Rim) : z.val ≠ 0 := by
  intro e
  have h := norm_rim z
  simp [e] at h

theorem norm_disk (z : K) : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property

theorem homeo_model : ∃ e : A ≃ₜ K, ∀ x : A, x.val ∈ frontier Sq ↔ ‖(e x).val‖ = 1 := by
  let L : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  have convex : Convex ℝ (L '' Sq) := sq_convex.linear_image Complex.equivRealProdCLM.symm.toLinearMap
  have compact := sq_compact.image L.continuous
  have interior_nonempty : (interior (L '' Sq)).Nonempty := by
    rw [← L.image_interior]
    exact sq_interior.image _
  obtain ⟨g,_,hg,hg'⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex interior_nonempty compact.isBounded
  rw [compact.isClosed.closure_eq, image_image] at hg
  rw [← L.image_frontier,image_image] at hg'
  let H := L.trans g
  have hH : H '' Sq = closedBall (0 : ℂ) 1 := hg
  have hF : H '' frontier Sq = sphere (0 : ℂ) 1 := hg'
  refine ⟨(H.image Sq).trans (Homeomorph.setCongr hH),?_⟩
  intro x
  change x.val ∈ frontier Sq ↔ ‖H x.val‖ = 1
  rw [← mem_sphere_zero_iff_norm, ← hF]
  exact ⟨fun h => ⟨x.val,h,rfl⟩,by
    rintro ⟨z,hz,he⟩
    exact H.injective he ▸ hz⟩

end Prism.Disk
