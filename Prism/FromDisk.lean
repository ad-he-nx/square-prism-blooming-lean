module

public import Prism.OmaCells
public import Prism.OmaRigid
public import Prism.OmaSolid

/-! Assembly of the public formulation. No choice of coordinates on the
material disk forces the motion: every admissible motion in the public
formulation pulls back to a motion of all the material points. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

theorem flat_injective : Function.Injective flat := by
  intro x y he
  have h : (x 0,x 1,(0:ℝ)) = (y 0,y 1,(0:ℝ)) := p3.injective he
  obtain ⟨h₀,h₁,_⟩ := (show x 0 = y 0 ∧ x 1 = y 1 ∧ (0:ℝ) = 0 from by
    simpa only [Prod.mk.injEq] using h)
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem flat_cont : Continuous flat := by
  have hc : Continuous (fun x : Paper => (x 0,x 1,(0:ℝ))) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.prodMk
      ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.prodMk continuous_const)
  exact p3.continuous.comp hc

theorem Chart.net {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold)
    (ht : ∀ p : Plate, Tri (region h p))
    (hd : Nonempty ((↥(domain h)) ≃ₜ Metric.closedBall (0 : Paper) 1)) :
    IsNet (body h) (domain h) fold flat :=
  ⟨cut_disk ht hf hd,hf.surface hh,hf.fold_disjoint hh,flat_cont.continuousOn,
    rigid_flat hh hf,fun _ _ _ _ he => flat_injective he,fun _ _ => rfl⟩

theorem fromDisk {h : ℝ} (hh : 0 < h)
    (upper : ∀ i, Tri {z | panel (U i) z})
    (lower : ∀ j, Tri {z | panel (lowerPiece j) z})
    (eval : ∃ fold : Paper → Space, ∀ a ∈ sheet h, fold (flatLabel h a) = foldedLabel h a)
    (hi : interior (domain h) = flatLabel h '' Prism.inside squareTiles h)
    (disc : Nonempty ((↥(domain h)) ≃ₜ Metric.closedBall (0 : Paper) 1))
    (no : ¬MaterialBloom h) :
    (∃ fold : Paper → Space, Chart h fold ∧ IsNet (body h) (domain h) fold flat ∧
      ¬ HasBlooming (body h) (domain h) fold flat) ∧ ¬ EveryNetBlooms := by
  obtain ⟨fold,hev⟩ := eval
  have hf : Chart h fold := ⟨hev,hi,fold_cont hev⟩
  have hn := hf.net hh (tri_region hh upper lower) disc
  have hm : ¬ HasBlooming (body h) (domain h) fold flat :=
    fun m => no (material_of_bloom hh hf m)
  refine ⟨⟨fold,hf,hn,hm⟩,?_⟩
  intro all
  obtain ⟨V,_,hV,hint⟩ := polyhedral_body hh
  have hall := all V
  dsimp only at hall
  rw [hV] at hall
  exact hm (hall hint _ _ _ hn)

end Prism.Oma
