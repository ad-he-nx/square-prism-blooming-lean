module

public import Prism.Counterexample

/-! The construction in the first part of Theorem 1 works at every
positive height. Only the obstruction to motion requires a small height. -/
public section

namespace Prism
open Poly Oma OMA.S_wp_connellys_blooming_conjecture

theorem development {h : ℝ} (hh : 0 < h) :
    VerifiedDrawing h ∧
    (∃ γ : ℝ → Pt, Continuous γ ∧ Set.InjOn γ (Set.Icc 0 1) ∧
      γ '' Set.Icc 0 1 = cutTrace h ∧ γ 0 = (0,0,h) ∧ γ 1 = (1,1,h)) ∧
    Solid.vertices h ⊆ cutTrace h ∧
    ∃ fold : Paper → Space, Chart h fold ∧
      fold '' interior (domain h) = frontier (body h) \ p3 '' cutTrace h ∧
      Function.Injective flat ∧ IsNet (body h) (domain h) fold flat := by
  obtain ⟨fold,hev⟩ := exists_fold hh
  have hf : Chart h fold := ⟨hev,interior_domain hh,fold_cont hev⟩
  have ht := tri_region hh (upper_tri realizedDiskJoin) (lower_tri realizedDiskJoin)
  have hd := disk_domain hh (upper_disk realizedDiskJoin) (lower_disk realizedDiskJoin)
  exact ⟨verified hh,cutTrace_arc hh,cutTrace_vertices hh,fold,hf,
    hf.cut_surface hh,flat_injective,hf.net hh ht hd⟩

end Prism
