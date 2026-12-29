module

public import Prism.Regions

@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

def xy (h : ℝ) (a : Label) : plane := p2.symm (flatLabel h a)
def layout (h : ℝ) : Set plane := xy h '' sheet h
def tile (h : ℝ) (p : Plate) : Set plane := draw h p '' region h p

def owner : Label → Plate
  | .b _ _ => .b
  | .e i _ _ => .e i
  | .u i _ _ => .u i
  | .f i _ _ => .f i
  | .l i _ _ => .l i

def coord : Label → plane
  | .b x y | .u _ x y | .l _ x y | .e _ x y | .f _ x y => (x,y)

@[simp] theorem label_owner (p : Plate) (x y : ℝ) : owner (p.atXY x y) = p := by cases p <;> rfl
@[simp] theorem label_coord (p : Plate) (x y : ℝ) : coord (p.atXY x y) = (x,y) := by cases p <;> rfl
@[simp] theorem at_label (a : Label) : (owner a).atXY (coord a).1 (coord a).2 = a := by
  cases a <;> rfl

variable {h : ℝ} {a b : Label} {p : Plate} {z : plane}

theorem sheet_region (h : ℝ) (a : Label) : coord a ∈ region h (owner a) ↔ a ∈ sheet h := by
  cases a <;> rfl

theorem xy_at (h : ℝ) (p : Plate) (z : plane) :
    xy h (p.atXY z.1 z.2) = draw h p z := by
  change p2.symm (paperAt h p z) = _
  rw [← paper_eq]
  exact p2.symm_apply_apply _

theorem xy_owner (h : ℝ) (a : Label) : xy h a = draw h (owner a) (coord a) := by
  rw [← xy_at,at_label]

theorem xy_label (h : ℝ) (a : Label) : p2 (xy h a) = flatLabel h a := p2.apply_symm_apply _

theorem domain_eq (h : ℝ) : domain h = p2 '' layout h := by
  rw [domain,layout,image_image]
  simp only [xy_label]

theorem xy_exact (hh : 0 < h) (ha : a ∈ sheet h) (hb : b ∈ sheet h) :
    xy h a = xy h b ↔ Glued h a b := by
  rw [← label_exact hh ha hb]; exact p2.symm.injective.eq_iff

theorem xy_glued (h : ℝ) (g : Glued h a b) : xy h a = xy h b := by
  unfold xy flatLabel
  rw [g.eval (spread_rigid h)]

theorem xy_inj (hh : 0 < h) : InjOn (xy h) (Prism.inside squareTiles h) :=
  fun _ ha _ hb he => label_inj hh ha hb (p2.symm.injective he)

theorem xy_tile (ha : a ∈ sheet h) : xy h a ∈ tile h (owner a) :=
  ⟨_,(sheet_region h a).mpr ha,(xy_owner h a).symm⟩

theorem tile_label (hz : z ∈ tile h p) : ∃ a ∈ sheet h, owner a = p ∧ xy h a = z := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨p.atXY v.1 v.2,hv,label_owner _ _ _,xy_at _ _ _⟩

theorem tile_sub (h : ℝ) (p : Plate) : tile h p ⊆ layout h := by
  intro z hz
  obtain ⟨a,ha,_,rfl⟩ := tile_label hz
  exact ⟨a,ha,rfl⟩

theorem tile_compact (h : ℝ) (p : Plate) : IsCompact (tile h p) :=
  (region_compact h p).image (draw h p).continuous

theorem tile_int (h : ℝ) (a : Label) :
    xy h a ∈ interior (tile h (owner a)) ↔ coord a ∈ interior (region h (owner a)) := by
  rw [xy_owner,tile,← Homeomorph.image_interior]
  exact (draw h (owner a)).injective.mem_set_image

theorem tile_int_iff (h : ℝ) (p : Plate) (v : plane) :
    xy h (p.atXY v.1 v.2) ∈ interior (tile h p) ↔ v ∈ interior (region h p) := by
  rw [xy_at,tile,← Homeomorph.image_interior]
  exact (draw h p).injective.mem_set_image

instance plate_finite : Finite Plate := by
  let f : Option (Side × Side) → Plate
    | none => .b
    | some ((false,false),i) => .e i
    | some ((false,true),i) => .u i
    | some ((true,false),i) => .f i
    | some ((true,true),i) => .l i
  apply Finite.of_surjective f
  intro p
  cases p with
  | b => exact ⟨none,rfl⟩
  | e i => exact ⟨some ((false,false),i),rfl⟩
  | u i => exact ⟨some ((false,true),i),rfl⟩
  | f i => exact ⟨some ((true,false),i),rfl⟩
  | l i => exact ⟨some ((true,true),i),rfl⟩

theorem layout_eq (h : ℝ) : layout h = ⋃ p, tile h p := by
  refine Set.Subset.antisymm ?_ (iUnion_subset (tile_sub _))
  rintro _ ⟨a,ha,rfl⟩
  exact mem_iUnion.mpr ⟨owner a,xy_tile ha⟩

end Prism.Oma
