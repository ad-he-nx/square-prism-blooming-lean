module

public import Prism.HingeEdges

/-! Identification of the topological interior with the labels used in
the motion proof. Hinge ends are limits of free strip edges. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material Filter Topology OMA.S_wp_connellys_blooming_conjecture

variable {h : ℝ} {a : Label}

theorem stripLabel (hh : 0 < h) {z : plane} (hs : StripAt h z) (hi : z ∈ interior (layout h)) :
    z ∈ xy h '' Prism.inside squareTiles h := by
  rcases hs with ⟨i,d,y,hd,hy,rfl⟩|⟨i,x,d,hx,hd,rfl⟩
  · have hc : Continuous (fun t => xy h (.e i t y)) := by
      have he : (fun t => xy h (.e i t y)) = fun t => draw h (.e i) (t,y) :=
        funext fun _ => xy_at h (.e i) (_,y)
      rw [he]; exact (draw h (.e i)).continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨t,ht,ht'⟩ := extend_end hc hh hd hi
    exact ⟨.e i d y,⟨hd,eind hh hy ht ht'⟩,rfl⟩
  have hc : Continuous (fun t => xy h (.f i x t)) := by
    have he : (fun t => xy h (.f i x t)) = fun t => draw h (.f i) (x,t) :=
      funext fun _ => xy_at h (.f i) (x,_)
    rw [he]; exact (draw h (.f i)).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,ht'⟩ := extend_end hc hh hd hi
  exact ⟨.f i x d,⟨findF hh hx ht ht',hd⟩,rfl⟩

theorem interior_layout (hh : 0 < h) :
    interior (layout h) = xy h '' Prism.inside squareTiles h := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (show z ∈ layout h from interior_subset hz)
    by_cases hs : StripAt h (xy h a)
    · exact stripLabel hh hs hz
    have hg : ∀ b, Glued h a b → a = b :=
      fun _ g => (glued_cases hh g).resolve_right (fun k => hs k.1)
    have h' := region_inside hh _ (uniquePoint hh ha hz hg)
    rw [at_label] at h'; exact ⟨a,h',rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  have ht (p : Plate) (x y : ℝ) (hp : (x,y) ∈ interior (region h p)) :
      xy h (p.atXY x y) ∈ interior (layout h) :=
    interior_mono (tile_sub _ _) ((tile_int_iff h p (x,y)).mpr hp)
  cases a with
  | e i d y => exact Eopen ha.1 ha.2
  | f i x d => exact Fopen ha.2 ha.1
  | b x y => exact ht .b x y ((region_spec hh .b x y).mpr ha)
  | u i x y => exact ht (.u i) x y ((region_spec hh (.u i) x y).mpr ha)
  | l i x y => exact ht (.l i) x y ((region_spec hh (.l i) x y).mpr ha)

theorem interior_domain (hh : 0 < h) :
    interior (domain h) = flatLabel h '' Prism.inside squareTiles h := by
  rw [domain_eq]
  change interior (p2.toHomeomorph '' layout h) = _
  rw [← Homeomorph.image_interior,interior_layout hh,image_image]
  change (fun a => p2 (xy h a)) '' _ = _
  simp only [xy_label]

theorem exists_fold (hh : 0 < h) :
    ∃ fold : Paper → Space, ∀ a ∈ sheet h, fold (flatLabel h a) = foldedLabel h a := by
  classical
  let f (z : Paper) := if hz : z ∈ domain h then foldedLabel h (Classical.choose hz) else 0
  refine ⟨f,fun a ha => ?_⟩
  have hz : flatLabel h a ∈ domain h := ⟨a,ha,rfl⟩
  rw [show f (flatLabel h a) = _ from dite_eq_left hz]
  obtain ⟨h1,h2⟩ := Classical.choose_spec hz
  have he := (label_exact hh h1 ha).mp h2
  exact congrArg p3 (he.eval (origin_rigid h))

end Prism.Oma
