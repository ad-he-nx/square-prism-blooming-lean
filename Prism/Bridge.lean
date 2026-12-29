module

public import Prism.DiskTree
public import Prism.FromDisk
public import Prism.Prescribed

/-! A single height threshold works simultaneously for the material proof
and the public disk-based formulation. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

theorem transfer
    (ud : ∀ i, IsDisk {z | panel (U i) z} (frontier {z | panel (U i) z}))
    (ld : ∀ j, IsDisk {z | panel (lowerPiece j) z} (frontier {z | panel (lowerPiece j) z}))
    (ut : ∀ i, Tri {z | panel (U i) z})
    (lt : ∀ j, Tri {z | panel (lowerPiece j) z}) :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      VerifiedDrawing h ∧ ¬ MaterialBloom h ∧
      (∃ fold : Paper → Space, Chart h fold ∧ IsNet (body h) (domain h) fold flat ∧
        ¬ HasBlooming (body h) (domain h) fold flat) ∧ ¬ EveryNetBlooms := by
  obtain ⟨H,hH,hh⟩ := prescribed
  refine ⟨H,hH,?_⟩
  intro h h0 h1
  obtain ⟨hd,hm⟩ := hh h h0 h1
  exact ⟨hd,hm,fromDisk h0 ut lt (exists_fold h0) (interior_domain h0) (disk_domain h0 ud ld) hm⟩

end Prism.Oma
