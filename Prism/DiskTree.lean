module

public import Prism.DiskAttach
public import Prism.OmaSolid

/-! Gluing the entire tree. The induction peels off a plate of greatest
depth and remembers all the exposed attachment intervals. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

def depth : Plate → ℕ
  | .b => 0
  | .e _ => 1
  | .u _ => 2
  | .f _ => 3
  | .l _ => 4

theorem deeper (g : Gate) : depth g.below < depth g.above := by cases g <;> decide +revert

theorem strict_tail {p : Plate} {g : Gate} (h : g.inTail p) (hne : p ≠ g.above) :
    depth g.above < depth p := by
  cases g <;> cases p <;> simp [Gate.inTail,Gate.above,depth] at * <;> grind

theorem incoming (p : Plate) (h : p ≠ .b) : ∃ g : Gate, g.above = p := by
  cases p with
  | b => contradiction
  | e i => exact ⟨.be i,rfl⟩
  | u i => exact ⟨.eu i,rfl⟩
  | f i => exact ⟨.uf i,rfl⟩
  | l i => exact ⟨.fl i,rfl⟩

theorem level_zero {p : Plate} (hp : depth p ≤ 0) : p = .b := by
  cases p <;> simp [depth] at *

theorem tree {h : ℝ} (hh : 0 < h) (hd : ∀ p, IsDisk (tile h p) (frontier (tile h p)))
    (s : Set Plate) (hr : .b ∈ s) (hc : ∀ g : Gate, g.above ∈ s → g.below ∈ s) :
    Built h s := by
  classical
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image (Set.toFinite s).toFinset depth
    ⟨.b,by simpa using hr⟩
  simp only [Set.Finite.mem_toFinset] at hp hm
  by_cases hb : p = .b
  · subst p
    have hs : s = {.b} := by
      exact Set.Subset.antisymm (fun q hq => level_zero (hm q hq)) (singleton_subset_iff.mpr hr)
    subst s
    refine ⟨frontier (tile h .b),?_,?_⟩
    · rw [assemble,biUnion_singleton]; exact hd _
    intro g _ hg
    change g.below = .b at hg
    simpa only [hg] using g.low hh
  obtain ⟨g,rfl⟩ := incoming p hb
  have hr' : Plate.b ∈ s \ {g.above} := ⟨hr,Ne.symm hb⟩
  have hd' : ∀ k : Gate, k.above ∈ s \ {g.above} → k.below ∈ s \ {g.above} := by
    intro k hk
    refine ⟨hc k hk.1,?_⟩
    change k.below ≠ g.above
    intro he
    have hk' := deeper k; rw [he] at hk'
    exact hk'.not_ge (hm _ hk.1)
  have ih := tree hh hd _ hr' hd'
  have ht : ∀ q ∈ s \ {g.above}, ¬g.inTail q := by
    intro q hq hq'
    exact (strict_tail hq' hq.2).not_ge (hm q hq.1)
  have hl : g.below ∈ s \ {g.above} := by
    refine ⟨hc g hp,?_⟩
    change g.below ≠ g.above
    exact fun e => (deeper g).ne (congrArg depth e)
  simpa only [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hp] using
    add_plate hh ih ht hl (hd g.above)
termination_by s.ncard
decreasing_by
  apply Set.ncard_lt_ncard
  exact ⟨Set.sdiff_subset,fun h => (h hp).2 (Set.mem_singleton _)⟩
  exact Set.toFinite _

theorem tile_disk {h : ℝ} (hh : 0 < h)
    (hu : ∀ i, IsDisk {z | panel (U i) z} (frontier {z | panel (U i) z}))
    (hl : ∀ j, IsDisk {z | panel (lowerPiece j) z} (frontier {z | panel (lowerPiece j) z}))
    (p : Plate) : IsDisk (tile h p) (frontier (tile h p)) := by
  have hi := (region_connected hh p).nonempty
  have hk := region_compact h p
  unfold tile
  rw [← Homeomorph.image_frontier]
  apply IsDisk.image
  cases p with
  | b => exact hl none
  | u i =>
    rw [regU,← (gHome i).image_symm,← Homeomorph.image_frontier]
    exact (hu i).image _
  | l i =>
    rw [regL,← (gHome i).image_symm,← Homeomorph.image_frontier]
    exact (hl (some i)).image _
  | e i =>
    exact IsDisk.convex (by rw [regE]; exact (convex_Icc _ _).prod (convex_Icc _ _)) hk hi
  | f i =>
    exact IsDisk.convex (by rw [regF]; exact (convex_Icc _ _).prod (convex_Icc _ _)) hk hi

theorem disk_domain {h : ℝ} (hh : 0 < h)
    (hu : ∀ i, IsDisk {z | panel (U i) z} (frontier {z | panel (U i) z}))
    (hl : ∀ j, IsDisk {z | panel (lowerPiece j) z} (frontier {z | panel (lowerPiece j) z})) :
    Nonempty ((↥(domain h)) ≃ₜ Metric.closedBall (0 : Paper) 1) := by
  obtain ⟨B,hB,_⟩ := tree hh (tile_disk hh hu hl) univ (mem_univ _) (fun _ _ => mem_univ _)
  have he : assemble h univ = layout h := by simp [assemble,layout_eq]
  rw [he] at hB
  rw [domain_eq]
  exact paper_ball hB

end Prism.Oma
