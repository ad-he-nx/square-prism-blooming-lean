module

public import Prism.DiskCone

/-! Reparametrization of an arbitrary marked disk by a square, with
a specified boundary arc on its full left edge. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Function

abbrev X := ℝ × ℝ

theorem on_edge (x : A) : x.val ∈ frontier Sq ↔
    x.val.1 = 0 ∨ x.val.1 = 1 ∨ x.val.2 = 0 ∨ x.val.2 = 1 := by
  rw [frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
  simp only [mem_union,mem_prod,x.property.1,x.property.2,mem_insert_iff,mem_singleton_iff]
  tauto

def side (t : U) : A := ⟨(0,t.val),⟨⟨le_rfl,zero_le_one⟩,t.property⟩⟩

theorem side_cont : Continuous side := by unfold side; fun_prop

theorem side_inj : Injective side := by
  intro t s h
  exact Subtype.ext (congrArg (fun z : A => z.val.2) h)

theorem side_edge (t : U) : (side t).val ∈ frontier Sq := (on_edge _).mpr (Or.inl rfl)

theorem square_match {f : U → A} (hf : Continuous f) (hi : Injective f)
    (hb : ∀ t, (f t).val ∈ frontier Sq) :
    ∃ k : A ≃ₜ A, (∀ x, (k x).val ∈ frontier Sq ↔ x.val ∈ frontier Sq) ∧
      ∀ t, k (side t) = f t := by
  obtain ⟨e,he⟩ := homeo_model
  obtain ⟨r,hr,hr'⟩ := disk_match (e.continuous.comp side_cont) (e.injective.comp side_inj)
    (fun t => (he _).mp (side_edge t)) (e.continuous.comp hf) (e.injective.comp hi)
    (fun t => (he _).mp (hb t))
  refine ⟨e.trans (r.trans e.symm),?_,?_⟩
  · intro x
    change (e.symm (r (e x))).val ∈ frontier Sq ↔ x.val ∈ frontier Sq
    rw [he,he,e.apply_symm_apply,hr]
  · intro t
    change e.symm (r (e (side t))) = f t
    have eq : r (e (side t)) = e (f t) := hr' t
    rw [eq,e.symm_apply_apply]

structure Chart (D B : Set X) (f : ℝ → X) where
  map : A → X
  cont : Continuous map
  inj : Injective map
  covers : Set.range map = D
  edge : ∀ x, map x ∈ B ↔ x.val ∈ frontier Sq
  seam : ∀ t : U, map (side t) = f t.val

theorem chart {D B : Set X} (hd : IsDisk D B) {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1)) (hb : f '' Icc 0 1 ⊆ B) :
    Nonempty (Chart D B f) := by
  obtain ⟨e,he⟩ := hd
  have bD : B ⊆ D := by
    rw [← he]
    rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  have edge : ∀ x : A, (e x).val ∈ B ↔ x.val ∈ frontier Sq := by
    intro x
    rw [← he]
    constructor
    · rintro ⟨y,hy,eq⟩
      have e' : y = x := e.injective (Subtype.ext eq)
      subst y
      exact hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have bm : ∀ t : U, f t.val ∈ B := fun t => hb ⟨t.val,t.property,rfl⟩
  let g : U → ↥D := fun t => ⟨f t.val,bD (bm t)⟩
  have gc : Continuous g := hf.domRestrict.subtype_mk _
  have gi : Injective g := fun t s eq =>
    Subtype.ext (hi t.property s.property (congrArg (fun z : ↥D => z.val) eq))
  have ge : ∀ t, (e.symm (g t)).val ∈ frontier Sq := by
    intro t
    rw [← edge,e.apply_symm_apply]
    exact bm t
  obtain ⟨k,hk,hk'⟩ := square_match (e.symm.continuous.comp gc) (e.symm.injective.comp gi) ge
  refine ⟨⟨fun x => (e (k x)).val, continuous_subtypeVal.comp (e.continuous.comp k.continuous),
    Subtype.val_injective.comp (e.injective.comp k.injective),?_,?_,?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (e (k x)).property
    · intro hy
      obtain ⟨x,hx⟩ := (e.surjective.comp k.surjective) (⟨y,hy⟩ : ↥D)
      exact ⟨x,congrArg (fun z : ↥D => z.val) hx⟩
  · intro x
    exact (edge (k x)).trans (hk x)
  · intro t
    rw [hk',comp_apply,e.apply_symm_apply]

end Prism.Disk
