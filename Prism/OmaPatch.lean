module

public import Prism.OmaWall
public import Prism.OmaDistance
public import Prism.Regions

/-! Plate interiors in the material disk are open, connected and disjoint.
The folded image of each lies in the relative interior of one exposed
two-dimensional face. Conversely the only disk interior points outside
all these patches are on the horizontal hinges, where relative interior
membership is impossible. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture Material Poly

variable {h : ℝ} {fold : Paper → Space}

theorem patch_connected (hh : 0 < h) (p : Plate) : IsConnected (patch h p) :=
  (region_connected hh p).image _ (paper_cont h p).continuousOn

theorem on_facet (hh : 0 < h) (hf : Chart h fold) (p : Plate) :
    MapsTo fold (patch h p) (intrinsicInterior ℝ (facet h p)) := by
  rintro _ ⟨⟨x,y⟩,hx,rfl⟩
  have hm : p.atXY x y ∈ sheet h := inside_sheet _ (region_inside hh p hx)
  change fold (flatLabel h (p.atXY x y)) ∈ _
  rw [hf.eval _ hm]
  rw [region_spec hh] at hx
  cases p with
  | b =>
    obtain ⟨a,b,c,d⟩ := base_in (z:=(x,y)) hx
    exact inside_block (inside_range ⟨a,b⟩) (inside_range ⟨c,d⟩) (inside_point _)
  | u i =>
    obtain ⟨a,b,c,d⟩ := upper_in (i:=i) (z:=G i x y) hx
    rw [Plate.atXY,at_u]
    exact inside_block (inside_range ⟨a,b⟩) (inside_range ⟨c,d⟩) (inside_point _)
  | l i =>
    obtain ⟨a,b,c,d⟩ := lower_in (i:=i) (z:=G i x y) hx
    rw [Plate.atXY,at_l]
    exact inside_block (inside_range ⟨a,b⟩) (inside_range ⟨c,d⟩) (inside_point _)
  | e i =>
    obtain ⟨a,b,_⟩ := Folded.mark_range (i:=mate i) (a:=false) (x:=y) hx.2
    rw [Plate.atXY,at_e]
    exact on_lateral (mate i) ⟨a,b⟩ hx.1
  | f i =>
    obtain ⟨a,b,_⟩ := Folded.mark_range (i:=i) (a:=true) (x:=x) hx.1
    rw [Plate.atXY,at_f]
    have hd : y ∈ Ioo (0:ℝ) h := hx.2
    exact on_lateral i ⟨a,b⟩ ⟨sub_pos.mpr hd.2,sub_lt_self _ hd.1⟩

private def plateOf : Label → Plate
  | .b _ _ => .b
  | .u i _ _ => .u i
  | .l i _ _ => .l i
  | .e i _ _ => .e i
  | .f i _ _ => .f i

private theorem at_plate (p : Plate) (x y : ℝ) : plateOf (p.atXY x y) = p := by
  cases p <;> rfl

theorem patch_unique (hh : 0 < h) {p q : Plate} {x : Paper}
    (hp : x ∈ patch h p) (hq : x ∈ patch h q) : p = q := by
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨w,hw,he⟩ := hq
  have hlabel := label_inj hh (region_inside hh q hw) (region_inside hh p hz) he
  rw [← at_plate p z.1 z.2,← at_plate q w.1 w.2,hlabel]

theorem patch_at (hh : 0 < h) (hf : Chart h fold) {F : Set Space}
    (he : IsExposed ℝ (body h) F) (hr : Module.finrank ℝ (vectorSpan ℝ F) = 2)
    {x : Paper} (hx : x ∈ interior (domain h)) (hfx : fold x ∈ intrinsicInterior ℝ F) :
    ∃ p, x ∈ patch h p := by
  rw [hf.inside] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  rw [hf.eval a (inside_sheet _ ha)] at hfx
  cases a with
  | b x y => exact ⟨.b,(x,y),(region_spec hh _ x y).mpr ha,rfl⟩
  | u i x y => exact ⟨.u i,(x,y),(region_spec hh _ x y).mpr ha,rfl⟩
  | l i x y => exact ⟨.l i,(x,y),(region_spec hh _ x y).mpr ha,rfl⟩
  | e i d y =>
    change d ∈ Icc 0 h ∧ eMark (mate i) y at ha
    rw [at_e] at hfx
    exact ⟨.e i,(d,y),(region_spec hh (.e i) d y).mpr
      ⟨wall_strict he hr hfx ha.1,ha.2⟩,rfl⟩
  | f i x d =>
    change fMark i x ∧ d ∈ Icc 0 h at ha
    rw [at_f] at hfx
    have hs := wall_strict he hr hfx
      ⟨sub_nonneg.mpr ha.2.2,sub_le_self _ ha.2.1⟩
    have hd : d ∈ Ioo (0:ℝ) h := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    exact ⟨.f i,(x,d),(region_spec hh (.f i) x d).mpr ⟨ha.1,hd⟩,rfl⟩

theorem in_one_patch (hh : 0 < h) {U : Set Paper} (hu : IsPreconnected U)
    (hc : ∀ x ∈ U, ∃ p, x ∈ patch h p) {p : Plate} {x : Paper}
    (hx : x ∈ U) (hp : x ∈ patch h p) : U ⊆ patch h p := by
  let V := ⋃ q : Plate, ⋃ (_ : q ≠ p), patch h q
  have ho : IsOpen V := isOpen_iUnion (fun q => isOpen_iUnion (fun _ => patch_open h q))
  have hd : Disjoint (patch h p) V := by
    rw [disjoint_left]
    intro y hy hv
    obtain ⟨q,hq⟩ := mem_iUnion.mp hv
    obtain ⟨hn,hq⟩ := mem_iUnion.mp hq
    exact hn (patch_unique hh hq hy)
  refine hu.subset_left_of_subset_union (patch_open h p) ho hd ?_ ⟨x,hx,hp⟩
  intro y hy
  obtain ⟨q,hq⟩ := hc y hy
  rcases eq_or_ne q p with rfl|hn
  · exact Or.inl hq
  · exact Or.inr (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hn,hq⟩⟩)

theorem rigid_flat (hh : 0 < h) (hf : Chart h fold) :
    RigidOnPlates (body h) (domain h) fold flat := by
  intro F he hr U hu hi hm x hx y hy
  have hc : ∀ z ∈ U, ∃ p, z ∈ patch h p := fun _ hz =>
    patch_at hh hf he hr (hi hz) (hm hz)
  obtain ⟨p,hp⟩ := hc x hx
  exact dist_on_patch hh hf hp (in_one_patch hh hu hc hx hp hy)

end Prism.Oma
