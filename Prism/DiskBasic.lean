module

public import Prism.DiskDef
public import Mathlib.Analysis.Convex.GaugeRescale

/-! Convex disks and homeomorphic images, with their distinguished boundaries. -/
@[expose] public noncomputable section
namespace Prism
open Set

theorem sq_compact : IsCompact Sq := isCompact_Icc.prod isCompact_Icc
theorem sq_closed : IsClosed Sq := sq_compact.isClosed
theorem sq_convex : Convex ℝ Sq := (convex_Icc 0 1).prod (convex_Icc 0 1)

theorem sq_interior : (interior Sq).Nonempty := by
  rw [Sq,interior_prod_eq,interior_Icc]
  have h := nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)
  exact h.prod h

theorem sq_disk : IsDisk Sq (frontier Sq) := by
  refine ⟨Homeomorph.refl _,?_⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hm
    exact ⟨⟨p,sq_closed.frontier_subset hm⟩,hm,rfl⟩

theorem IsDisk.image {D B : Set (ℝ × ℝ)} (h : IsDisk D B) (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    IsDisk (e '' D) (e '' B) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.trans (e.image D),?_⟩
  rw [← hφ,image_image]
  rfl

theorem IsDisk.convex {D : Set (ℝ × ℝ)} (hc : Convex ℝ D) (hk : IsCompact D)
    (hn : (interior D).Nonempty) : IsDisk D (frontier D) := by
  obtain ⟨e,_,hD,hF⟩ := exists_homeomorph_image_eq sq_convex sq_interior
    (NormedSpace.isVonNBounded_of_isBounded _ sq_compact.isBounded) hc hn
    (NormedSpace.isVonNBounded_of_isBounded _ hk.isBounded)
  rw [sq_closed.closure_eq,hk.isClosed.closure_eq] at hD
  rw [← hF,← hD]
  exact sq_disk.image e

end Prism
