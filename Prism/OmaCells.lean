module

public import Prism.OmaRectangle
public import Prism.OmaAffine

/-! Transporting each local triangulation through its affine planar chart
gives the finite cells in the public definition of a cut disk. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

theorem Tri.push {D : Set plane} (ht : Tri D) {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (e : plane ≃ₜ V) (a : plane →ᵃ[ℝ] V) (he : ⇑e = ⇑a) :
    ∃ s : Finset (Fin 3 → V), e '' D = ⋃ v ∈ s, convexHull ℝ (range v) ∧
      ∀ v ∈ s, (interior (convexHull ℝ (range v))).Nonempty := by
  classical
  obtain ⟨s,hs,hv⟩ := ht
  let f : (Fin 3 → plane) → Fin 3 → V := fun v => e ∘ v
  have eq (v : Fin 3 → plane) :
      convexHull ℝ (range (f v)) = e '' convexHull ℝ (range v) := by
    unfold f
    rw [Set.range_comp,he,AffineMap.image_convexHull]
  refine ⟨s.image f,?_,?_⟩
  · rw [hs]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨v,hv,hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨f v,Finset.mem_image_of_mem f hv,
        (eq v).symm ▸ (mem_image_of_mem e hz)⟩
    · intro hx
      obtain ⟨w,hw,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      rw [eq] at hx
      obtain ⟨z,hz,rfl⟩ := hx
      exact ⟨z,mem_iUnion₂.mpr ⟨v,hv,hz⟩,rfl⟩
  · intro w hw
    obtain ⟨v,hsw,rfl⟩ := Finset.mem_image.mp hw
    rw [eq,← e.image_interior]
    exact (hv v hsw).image e

theorem Tri.orient {D : Set plane} (ht : Tri D) (i : Side) : Tri (gHome i ⁻¹' D) := by
  rw [← (gHome i).image_symm]
  exact ht.push (gHome i).symm (Aff.orient i) (Aff.orient_home i)

theorem tri_region {h : ℝ} (hh : 0 < h)
    (upper : ∀ i, Tri {z | panel (U i) z})
    (lower : ∀ j, Tri {z | panel (lowerPiece j) z})
    (p : Plate) : Tri (region h p) := by
  cases p with
  | b => exact lower none
  | u i => exact (upper i).orient i
  | l i => exact (lower (some i)).orient i
  | e i =>
    rw [regE]
    exact tri_rectangle hh (endsE (mate i)).1
  | f i =>
    rw [regF]
    exact tri_rectangle (endsF i).1 hh

theorem tri_piece {h : ℝ} {p : Plate} (ht : Tri (region h p)) :
    ∃ s : Finset (Fin 3 → Paper), piece h p = ⋃ v ∈ s, triangle v ∧
      ∀ v ∈ s, (interior (triangle v)).Nonempty :=
  ht.push (toPaper h p) (Aff.chart h p) (Aff.chart_eq h p)

theorem cut_disk {h : ℝ} {fold : Paper → Space}
    (ht : ∀ p : Plate, Tri (region h p))
    (hf : Chart h fold)
    (hd : Nonempty ((↥(domain h)) ≃ₜ Metric.closedBall (0 : Paper) 1)) :
    IsCutDisk (domain h) fold := by
  classical
  let : Fintype Plate := Fintype.ofFinite _
  choose s hs hv using (fun p => tri_piece (ht p))
  let cells := Finset.univ.biUnion s
  refine ⟨hd,hf.cont,cells,?_,?_⟩
  · rw [domain_pieces]
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      rw [hs] at hp
      obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨v,Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hv⟩,hx⟩
    · intro hx
      obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hv
      refine mem_iUnion.mpr ⟨p,?_⟩
      rw [hs]
      exact mem_iUnion₂.mpr ⟨v,hp,hx⟩
  · intro v hm
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hm
    refine ⟨hv p v hp,Aff.folding h p,(piece_affine hf.eval p).mono ?_⟩
    rw [hs]
    exact subset_iUnion₂_of_subset v hp (Subset.refl _)

end Prism.Oma
