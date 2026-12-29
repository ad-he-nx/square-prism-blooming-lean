module

public import Prism.OmaDefs
public import Prism.Disk
public import Prism.FoldTrace

/-! Transport of the solid, closed and open images, and disk to the
Euclidean coordinate conventions of the public formulation. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture

theorem polyhedral_body {h : ℝ} (hh : 0 < h) :
    ∃ V : Finset Space, V.card = 8 ∧ convexHull ℝ (V : Set Space) = body h ∧
        (interior (body h)).Nonempty := by
  let V := p3 '' Solid.vertices h
  have hf : V.Finite := (Solid.vertices_finite h).image p3
  refine ⟨hf.toFinset,?_,?_,?_⟩
  · rw [← Set.ncard_coe_finset,hf.coe_toFinset,show V = _ from rfl,
      Set.ncard_image_of_injective _ p3.injective,Solid.vertices_eight hh]
  · rw [hf.coe_toFinset]
    change convexHull ℝ (p3.toLinearMap '' Solid.vertices h) = p3 '' Solid.box h
    rw [← LinearMap.image_convexHull,Solid.hull_eq hh]
    rfl
  · change (interior (p3.toHomeomorph '' Solid.box h)).Nonempty
    rw [← p3.toHomeomorph.image_interior]
    exact (Solid.interior_nonempty hh).image _

theorem Chart.surface {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold) :
    fold '' domain h = frontier (body h) := by
  change _ = frontier (p3.toHomeomorph '' Solid.box h)
  rw [← p3.toHomeomorph.image_frontier,← covers hh, domain,image_image,image_image]
  exact image_congr hf.eval

theorem Chart.cut_surface {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold) :
    fold '' interior (domain h) = frontier (body h) \ p3 '' cutTrace h := by
  change _ = frontier (p3.toHomeomorph '' Solid.box h) \ _
  rw [← p3.toHomeomorph.image_frontier]
  change _ = p3 '' frontier (Solid.box h) \ _
  rw [← image_sdiff p3.injective,← open_cover hh,hf.inside,image_image,image_image]
  exact image_congr (fun _ hx => hf.eval _ (interior_labels hx))

theorem Chart.fold_disjoint {h : ℝ} (hh : 0 < h) {fold : Paper → Space} (hf : Chart h fold) :
    WithoutOverlap (domain h) fold := by
  intro x hx y hy he
  rw [hf.inside] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [hf.eval a (interior_labels ha),hf.eval b hb] at he
  have hp := folded_identification hh ha hb (p3.injective he) (spread_rigid h)
  unfold flatLabel
  rw [hp]

theorem paper_ball {D B : Set (ℝ × ℝ)} (hd : IsDisk D B) :
    Nonempty (↥(p2 '' D) ≃ₜ ↥(Metric.closedBall (0 : Paper) 1)) := by
  obtain ⟨e,_⟩ := hd
  let L := p2.toHomeomorph
  have hc : Convex ℝ (L '' Sq) := sq_convex.linear_image p2.toLinearMap
  have hk := sq_compact.image L.continuous
  have hn : (interior (L '' Sq)).Nonempty := by
    rw [← L.image_interior]
    exact sq_interior.image _
  obtain ⟨g,_,hg,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hn hk.isBounded
  rw [hk.isClosed.closure_eq] at hg
  exact ⟨(L.image D).symm.trans (e.symm.trans ((L.image Sq).trans
    ((g.image _).trans (Homeomorph.setCongr hg))))⟩

end Prism.Oma
