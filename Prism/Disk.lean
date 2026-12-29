module

public import Prism.DiskHalves

/-! Gluing two closed disks along a common boundary arc. The two
endpoints remain on the distinguished boundary of the union. -/
@[expose] public noncomputable section
namespace Prism
open Set Function

theorem IsDisk.boundary_subset {D B : Set (ℝ × ℝ)} (h : IsDisk D B) : B ⊆ D := by
  obtain ⟨e,he⟩ := h
  rw [← he]
  rintro _ ⟨x,_,rfl⟩
  exact (e x).property

namespace Disk

theorem present {T : Type} [TopologicalSpace T] [CompactSpace T] {D B : Set X}
    (hB : B ⊆ D) {f : T → A} {g : T → X} (hf : Continuous f) (hg : Continuous g)
    (sf : Surjective f) (sg : Set.range g = D) (same : ∀ a b, f a = f b ↔ g a = g b)
    (edge : ∀ a, g a ∈ B ↔ (f a).val ∈ frontier Sq) : IsDisk D B := by
  let k : T → ↥D := fun t => ⟨g t,sg.subset ⟨t,rfl⟩⟩
  have kc : Continuous k := hg.subtype_mk _
  have ks : Surjective k := by
    intro x
    obtain ⟨a,ha⟩ := sg.symm.subset x.property
    exact ⟨a,Subtype.ext ha⟩
  have keq : ∀ a b, f a = f b ↔ k a = k b := by
    intro a b
    rw [same]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : ↥D => z.val) h⟩
  obtain ⟨e,he⟩ := descend hf kc sf ks keq
  refine ⟨e,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := sf y
    change (e (f a)).val ∈ B
    rw [he]
    exact (edge _).mpr hy
  · intro hx
    obtain ⟨a,ha⟩ := sg.symm.subset (hB hx)
    refine ⟨f a,(edge a).mp (ha.symm ▸ hx),?_⟩
    change (e (f a)).val = x
    rw [he]
    exact ha

theorem Chart.half_boundary {D B E F : Set X} {f : ℝ → X} (c : Chart D B f)
    (he : D ∩ E = f '' Icc 0 1) (hB : f '' Icc 0 1 ⊆ B) (hF : F ⊆ E)
    (b : Bool) (x : A) :
    c.map x ∈ (B ∪ F) \ f '' Ioo 0 1 ↔ (half b x).val ∈ frontier Sq := by
  have e : c.map x ∈ B ∪ F ↔ c.map x ∈ B := by
    constructor
    · rintro (hb|hf)
      · exact hb
      · exact hB (he.subset ⟨c.mem x,hF hf⟩)
    · exact Or.inl
  rw [mem_sdiff,e,c.edge,c.on_seam,half_edge]

theorem paste {D B E F : Set X} {f : ℝ → X} (c : Chart D B f) (d : Chart E F f)
    (hDE : D ∩ E = f '' Icc 0 1) (hB : f '' Icc 0 1 ⊆ B) (hF : f '' Icc 0 1 ⊆ F)
    (bd : B ⊆ D) (fe : F ⊆ E) : IsDisk (D ∪ E) ((B ∪ F) \ f '' Ioo 0 1) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp sq_compact
  refine present (sdiff_subset.trans (union_subset_union bd fe))
    ((half_cont false).sumElim (half_cont true)) (c.cont.sumElim d.cont) halves_surj ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨x|x,rfl⟩
      · exact Or.inl (c.mem x)
      · exact Or.inr (d.mem x)
    · rintro (hz|hz)
      · obtain ⟨x,hx⟩ := c.covers.symm.subset hz
        exact ⟨Sum.inl x,hx⟩
      · obtain ⟨x,hx⟩ := d.covers.symm.subset hz
        exact ⟨Sum.inr x,hx⟩
  · rintro (x|x) (y|y)
    · exact (half_inj false).eq_iff.trans c.inj.eq_iff.symm
    · exact (halves_meet x y).trans (c.meet d hDE x y).symm
    · exact eq_comm.trans (((halves_meet y x).trans (c.meet d hDE y x).symm).trans eq_comm)
    · exact (half_inj true).eq_iff.trans d.inj.eq_iff.symm
  · rintro (x|x)
    · exact c.half_boundary hDE hB fe false x
    · rw [union_comm B F]
      exact d.half_boundary ((inter_comm E D).trans hDE) hF bd true x

end Disk

theorem IsDisk.union {D B E F : Set (ℝ × ℝ)} (h : IsDisk D B) (k : IsDisk E F)
    {f : ℝ → ℝ × ℝ} (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (hDE : D ∩ E = f '' Icc 0 1) (hB : f '' Icc 0 1 ⊆ B) (hF : f '' Icc 0 1 ⊆ F) :
    IsDisk (D ∪ E) ((B ∪ F) \ f '' Ioo 0 1) := by
  obtain ⟨c⟩ := Disk.chart h hf hi hB
  obtain ⟨d⟩ := Disk.chart k hf hi hF
  exact Disk.paste c d hDE hB hF h.boundary_subset k.boundary_subset

end Prism
