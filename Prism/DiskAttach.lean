module

public import Prism.Tail

@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material

def reparam (a b x : ℝ) : ℝ := a+(b-a)*x

theorem reparam_closed {a b : ℝ} (h : a < b) :
    reparam a b '' Icc (0:ℝ) 1 = Icc a b := by
  ext t
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    unfold reparam; constructor <;> nlinarith
  rintro ⟨ht,ht'⟩
  have hp := sub_pos.mpr h
  refine ⟨(t-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ht) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  rw [reparam,mul_div_cancel₀ _ hp.ne']; ring

theorem reparam_open {a b : ℝ} (h : a < b) :
    reparam a b '' Ioo (0:ℝ) 1 = Ioo a b := by
  ext t
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    unfold reparam; constructor <;> nlinarith
  rintro ⟨ht,ht'⟩
  have hp := sub_pos.mpr h
  refine ⟨(t-a)/(b-a),⟨div_pos (sub_pos.mpr ht) hp,
    (div_lt_iff₀ hp).mpr (by linarith)⟩,?_⟩
  rw [reparam,mul_div_cancel₀ _ hp.ne']; ring

theorem closed_rim {D B : Set plane} (hd : IsDisk D B) : IsClosed B := by
  obtain ⟨f,rfl⟩ := hd
  let : CompactSpace (↥Sq) := isCompact_iff_compactSpace.mp sq_compact
  have hc : IsClosed {z : ↥Sq | z.val ∈ frontier Sq} := isClosed_frontier.preimage continuous_subtypeVal
  exact (hc.isCompact.image (continuous_subtypeVal.comp f.continuous)).isClosed

def assemble (h : ℝ) (s : Set Plate) : Set plane := ⋃ p ∈ s, tile h p

def Built (h : ℝ) (s : Set Plate) : Prop :=
  ∃ B, IsDisk (assemble h s) B ∧
    ∀ k : Gate, k.above ∉ s → k.below ∈ s → k.bank h ⊆ B

variable {h : ℝ} {g : Gate} {s : Set Plate}

theorem extent (hh : 0 < h) (hl : g.below ∈ s) (ht : ∀ p ∈ s, ¬g.inTail p) :
    assemble h s ∩ tile h g.above = g.bank h := by
  apply Set.Subset.antisymm
  · rintro z ⟨hs,hz⟩
    obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp hs
    exact g.across_tiles hh g.above_mem (ht p hp) hz hz'
  rintro _ ⟨t,ht',rfl⟩
  have hc := Gate.contacts hh ht'
  exact ⟨mem_iUnion₂.mpr ⟨_,hl,hc.1⟩,hc.2⟩

theorem attach_disk (hh : 0 < h) {B : Set plane} (hs : IsDisk (assemble h s) B)
    (ht : ∀ p ∈ s, ¬g.inTail p) (hl : g.below ∈ s) (hB : g.bank h ⊆ B)
    (hg : IsDisk (tile h g.above) (frontier (tile h g.above))) :
    IsDisk (assemble h (insert g.above s))
      ((B ∪ frontier (tile h g.above)) \ g.middle h) := by
  let f := g.pos h ∘ reparam g.lo g.hi
  have hf : Continuous f := (g.pos_cont h).comp (by unfold reparam; fun_prop)
  have hi : Function.Injective f := by
    intro x y he
    have e := (g.pos_inj h) he
    exact mul_left_cancel₀ (sub_pos.mpr g.order).ne' (add_left_cancel e)
  have h1 : f '' Icc 0 1 = g.bank h := by
    rw [show f = _ from rfl, image_comp,reparam_closed g.order]; rfl
  have h2 : f '' Ioo 0 1 = g.middle h := by
    rw [show f = _ from rfl, image_comp,reparam_open g.order]; rfl
  have hp := hs.union hg hf.continuousOn hi.injOn
    ((extent hh hl ht).trans h1.symm) (by rw [h1]; exact hB) (by rw [h1]; exact g.high hh)
  rw [h2] at hp
  rw [assemble,biUnion_insert,union_comm]; exact hp

theorem add_plate (hh : 0 < h) (hs : Built h s)
    (ht : ∀ p ∈ s, ¬g.inTail p) (hl : g.below ∈ s)
    (hg : IsDisk (tile h g.above) (frontier (tile h g.above))) :
    Built h (insert g.above s) := by
  obtain ⟨B,hB,hk⟩ := hs
  have hgd := attach_disk hh hB ht hl (hk g (fun h => ht _ h g.above_mem) hl) hg
  refine ⟨_,hgd,fun k hu hd => ?_⟩
  have hn : k ≠ g := by rintro rfl; exact hu (mem_insert _ _)
  have hset : k.bank h ⊆ B ∪ frontier (tile h g.above) := by
    rcases mem_insert_iff.mp hd with he|he
    · exact (k.low hh).trans (by rw [he]; exact subset_union_right)
    exact (hk k (fun h => hu (mem_insert_of_mem _ h)) he).trans subset_union_left
  apply k.extend_middle (closed_rim hgd)
  intro z hz
  exact ⟨hset (image_mono Ioo_subset_Icc_self hz),Set.disjoint_left.mp (Gate.different hh hn) hz⟩

end Prism.Oma
