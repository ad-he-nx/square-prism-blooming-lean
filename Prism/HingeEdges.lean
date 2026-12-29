module

public import Prism.HingeOpen

@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material Filter Topology

variable {i : Side} {h d x y : ℝ} {a b : Label}

def StripAt (h : ℝ) (z : plane) : Prop :=
  (∃ i d y, d ∈ Icc 0 h ∧ eIncl (mate i) y ∧ xy h (.e i d y) = z) ∨
  (∃ i x d, fIncl i x ∧ d ∈ Icc 0 h ∧ xy h (.f i x d) = z)

def freeEdge (h : ℝ) : Label → Prop
  | .e _ d _ | .f _ _ d => 0 < d ∧ d < h
  | _ => False

theorem glued_cases (hh : 0 < h) (g : Glued h a b) :
    a = b ∨ (StripAt h (xy h a) ∧ ¬freeEdge h a ∧ ¬freeEdge h b) := by
  induction g with
  | be i y hy => exact .inr ⟨.inl ⟨i,0,y,⟨le_rfl,hh.le⟩,hy,rfl⟩,fun h => h.1.false,id⟩
  | eu i y hy => exact .inr ⟨.inl ⟨i,h,y,⟨hh.le,le_rfl⟩,hy,rfl⟩,fun h => h.2.false,id⟩
  | uf i x hx => exact .inr ⟨.inr ⟨i,x,0,hx,⟨le_rfl,hh.le⟩,rfl⟩,fun h => h.1.false,id⟩
  | fl i x hx => exact .inr ⟨.inr ⟨i,x,h,hx,⟨hh.le,le_rfl⟩,rfl⟩,fun h => h.2.false,id⟩
  | refl => exact .inl rfl
  | symm g ih =>
    rcases ih with rfl|⟨hp,hq,hr⟩
    · exact .inl rfl
    exact .inr ⟨(xy_glued h g) ▸ hp,hr,hq⟩
  | trans g k ih ih' =>
    rcases ih with rfl|⟨hp,hq,hr⟩
    · exact ih'
    rcases ih' with rfl|⟨_,_,hh'⟩
    · exact .inr ⟨hp,hq,hr⟩
    exact .inr ⟨hp,hq,hh'⟩

theorem uniquePoint (hh : 0 < h) (ha : a ∈ sheet h)
    (hi : xy h a ∈ interior (layout h))
    (hu : ∀ b, Glued h a b → a = b) : coord a ∈ interior (region h (owner a)) := by
  classical
  let X := ⋃ p ∈ ({owner a}ᶜ : Set Plate), tile h p
  have hc : IsClosed X := (Set.toFinite _).isClosed_biUnion (fun p _ => (tile_compact _ p).isClosed)
  have he : xy h a ∉ X := by
    intro he
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp he
    obtain ⟨b,hb,hb',hb''⟩ := tile_label hz
    obtain rfl := hu b ((xy_exact hh ha hb).mp hb''.symm)
    exact hp hb'.symm
  apply (tile_int _ _).mp
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [mem_interior_iff_mem_nhds.mp hi,hc.isOpen_compl.mem_nhds he] with z hz hz'
  rw [layout_eq] at hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  by_cases hh : p = owner a
  · subst p; exact hp
  exact (hz' (mem_iUnion₂.mpr ⟨p,hh,hp⟩)).elim

theorem eind (hh : 0 < h) (hy : eIncl (mate i) y) (hd : d ∈ Ioo (0:ℝ) h)
    (hi : xy h (.e i d y) ∈ interior (layout h)) : eMark (mate i) y := by
  have ha : Label.e i d y ∈ sheet h := ⟨Ioo_subset_Icc_self hd,hy⟩
  have hu : ∀ b, Glued h (.e i d y) b → Label.e i d y = b :=
    fun _ g => (glued_cases hh g).resolve_right (fun k => k.2.1 hd)
  exact ((region_spec hh (.e i) d y).mp (uniquePoint hh ha hi hu)).2

theorem findF (hh : 0 < h) (hx : fIncl i x) (hd : d ∈ Ioo (0:ℝ) h)
    (hi : xy h (.f i x d) ∈ interior (layout h)) : fMark i x := by
  have ha : Label.f i x d ∈ sheet h := ⟨hx,Ioo_subset_Icc_self hd⟩
  have hu : ∀ b, Glued h (.f i x d) b → Label.f i x d = b :=
    fun _ g => (glued_cases hh g).resolve_right (fun k => k.2.1 hd)
  exact ((region_spec hh (.f i) x d).mp (uniquePoint hh ha hi hu)).1

theorem extend_end {f : ℝ → plane} (hc : Continuous f) (hh : 0 < h) (hd : d ∈ Icc 0 h)
    (hi : f d ∈ interior (layout h)) : ∃ t ∈ Ioo (0:ℝ) h, f t ∈ interior (layout h) := by
  rw [← closure_Ioo hh.ne] at hd
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff.mp hd _ (isOpen_interior.preimage hc) hi
  exact ⟨t,ht',ht⟩

end Prism.Oma
