module

public import Prism.Disk
public import Prism.ShellData

/-!
The shelling covers exactly the closed panel. For one inclusion,
cancel the directed internal edges and use the winding number.
For the converse, the complementary part of the shelling disk
after removal of its designated boundary is connected.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

private theorem disk_middle {D B : Set plane} (h : IsDisk D B) : IsPreconnected (D \ B) := by
  obtain ⟨e,he⟩ := h
  let f : (interior Sq) → Sq := fun x => ⟨x.val,interior_subset x.property⟩
  let g : (interior Sq) → plane := fun x => (e (f x)).val
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have hg : Continuous g := continuous_subtypeVal.comp (e.continuous.comp hf)
  have heq : D \ B = range g := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨hx,hh⟩
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      have hi : y.val ∈ interior Sq := by
        by_contra hn
        have h' : y.val ∈ frontier Sq := by
          rw [sq_closed.frontier_eq]
          exact ⟨y.property,hn⟩
        exact hh ⟨y,h',congrArg Subtype.val hy⟩
      exact ⟨⟨y.val,hi⟩,congrArg Subtype.val hy⟩
    · rintro ⟨u,rfl⟩
      refine ⟨(e (f u)).property,?_⟩
      rintro ⟨y,hy,hy'⟩
      have h' : y = f u := e.injective (Subtype.ext hy')
      change y.val ∈ frontier Sq at hy
      rw [h',sq_closed.frontier_eq] at hy
      exact hy.2 u.property
  rw [heq]
  have : PreconnectedSpace (interior Sq) :=
    isPreconnected_iff_preconnectedSpace.mp sq_convex.interior.isPreconnected
  exact isPreconnected_range hg

namespace Ear
variable {p : Polygon} {ts : List Ear} {t : Ear} {z : plane}

theorem score_perm {es fs : List Segment} (h : es.Perm fs) (z : plane) :
    score es z = score fs z :=
  (h.map _).sum_eq

private theorem score_step (hj : t.join ts = true) (hn : ts.isEmpty = false) (z : plane) :
    score (outline (t::ts)) z = winding t.polygon z + score (outline ts) z := by
  simp only [join,Bool.and_eq_true,List.contains_iff_mem] at hj
  rw [outline,hn,score_perm (List.perm_cons_erase hj.1.1) z]
  simp only [score,winding,edge_list,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    crossing_swap, Bool.false_eq_true,ite_false]
  ring

theorem winding_outside (hs : shell ts = true) (h : z ∉ cover ts) :
    score (outline ts) z = 0 := by
  induction ts with
  | nil => simp [shell] at hs
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [shell,List.isEmpty,Bool.true_or,Bool.and_true] at hs
      rw [cover_one] at h
      exact winding_vanishes hs h
    | cons r rs =>
      rw [shell] at hs
      simp only [List.isEmpty,Bool.false_or,Bool.and_eq_true] at hs
      rw [cover_cons] at h
      rw [score_step hs.2.1 rfl,winding_vanishes hs.1 (fun hz => h (Or.inr hz)),
        ih hs.2.2 (fun hz => h (Or.inl hz)),add_zero]

theorem material_covered (hc : cert p ts = true) : {w | material p w} ⊆ cover ts := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro w hw
  by_contra hn
  have hh := winding_outside hc.1 hn
  rw [score_perm hc.2] at hh
  exact zero_ne_one (hh.symm.trans hw.2.2)

theorem cover_eq (glue : DiskJoin) (hp : CertifiedFace p) (hc : cert p ts = true) :
    cover ts = {w | panel p w} := by
  have hm := material_covered hc
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := shell_disk glue hc.1
  rw [edgeSet_perm hc.2] at hd
  have hs : (cover ts \ edgeSet (edgeList p)) ⊆ {w | material p w} := by
    refine connected_inside hp (disk_middle hd) ?_ ?_
    · exact fun _ hw e he hw' => hw.2 ⟨e,he,hw'⟩
    obtain ⟨x,hx⟩ := hp.connected.1
    exact ⟨x, ⟨hm hx,fun ⟨e,he,h⟩ => hx.2.1 e he h⟩,hx⟩
  ext w
  constructor
  · intro hw
    by_cases h : w ∈ edgeSet (edgeList p)
    · exact Or.inr h
    exact Or.inl (hs ⟨hw,h⟩)
  · rintro (hw|hw)
    · exact hm hw
    exact cover_sub hd hw

theorem panel_disk (glue : DiskJoin) (hp : CertifiedFace p) (hc : cert p ts = true) :
    IsDisk {w | panel p w} (frontier {w | panel p w}) := by
  have heq := cover_eq glue hp hc
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := shell_disk glue hc.1
  rw [edgeSet_perm hc.2,heq] at hd
  rw [frontier_panel hp]
  exact hd

theorem panel_tri (glue : DiskJoin) (hp : CertifiedFace p) (hc : cert p ts = true) :
    ∃ s : Finset (Fin 3 → ℝ × ℝ),
      {z | panel p z} = ⋃ v ∈ s, convexHull ℝ (range v) ∧
      ∀ v ∈ s, (interior (convexHull ℝ (range v))).Nonempty := by
  classical
  rw [← cover_eq glue hp hc]
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨(ts.map vertices).toFinset,?_,?_⟩
  · ext z
    simp only [mem_iUnion,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨t,ht,hz⟩
      exact ⟨t.vertices,⟨t,ht,rfl⟩,hz⟩
    · rintro ⟨v,⟨t,ht,rfl⟩,hz⟩
      exact ⟨t,ht,hz⟩
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact interior_nonempty (shell_positive hc.1 _ ht)

end Ear

open Ear

theorem realizedDiskJoin : DiskJoin := @IsDisk.union

theorem upper_disk (glue : DiskJoin) (i : Side) :
    IsDisk {w | panel (U i) w} (frontier {w | panel (U i) w}) :=
  panel_disk glue (upper_certified i) (upper_shell i)

theorem lower_disk (glue : DiskJoin) (j : Option Side) :
    IsDisk {w | panel (lowerPiece j) w} (frontier {w | panel (lowerPiece j) w}) :=
  panel_disk glue (lower_certified j) (lower_shell j)

theorem upper_tri (glue : DiskJoin) (i : Side) :
    ∃ s : Finset (Fin 3 → ℝ × ℝ),
      {z | panel (U i) z} = ⋃ v ∈ s, convexHull ℝ (range v) ∧
      ∀ v ∈ s, (interior (convexHull ℝ (range v))).Nonempty :=
  panel_tri glue (upper_certified i) (upper_shell i)

theorem lower_tri (glue : DiskJoin) (j : Option Side) :
    ∃ s : Finset (Fin 3 → ℝ × ℝ),
      {z | panel (lowerPiece j) z} = ⋃ v ∈ s, convexHull ℝ (range v) ∧
      ∀ v ∈ s, (interior (convexHull ℝ (range v))).Nonempty :=
  panel_tri glue (lower_certified j) (lower_shell j)

end Prism.Poly
