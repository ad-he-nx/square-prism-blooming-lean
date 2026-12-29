module

public import Prism.HingeGlue

@[expose] public noncomputable section
namespace Prism
open Poly

theorem attachedE {h y : ℝ} (hh : 0 < h) {i : Side} (hy : eIncl (mate i) y) :
    Label.e i 0 y ∈ sheet h ∧ Label.e i h y ∈ sheet h ∧
    Label.b (G i 0 y).1 (G i 0 y).2 ∈ sheet h ∧ Label.u i 0 y ∈ sheet h := by
  have hu : onEdge (edgeE (mate i)) (G i 0 y) :=
    (on_edgeE _ _).mpr ⟨y,hy,(swapG i 0 y).symm⟩
  obtain ⟨hb,he⟩ := rim_E (mate i)
  rw [mateMate] at he
  exact ⟨⟨⟨le_rfl,hh.le⟩,hy⟩,⟨⟨hh.le,le_rfl⟩,hy⟩,
    Or.inr ⟨_,hb,hu⟩,Or.inr ⟨_,he,hu⟩⟩

theorem attachedF {h x : ℝ} (hh : 0 < h) {i : Side} (hx : fIncl i x) :
    Label.f i x 0 ∈ sheet h ∧ Label.f i x h ∈ sheet h ∧
    Label.u i x 0 ∈ sheet h ∧ Label.l i x 0 ∈ sheet h := by
  have hu : onEdge (edgeF i) (G i x 0) := (on_edgeF _ _).mpr ⟨x,hx,rfl⟩
  obtain ⟨hl,he⟩ := rim_F i
  exact ⟨⟨hx,le_rfl,hh.le⟩,⟨hx,hh.le,le_rfl⟩,
    Or.inr ⟨_,he,hu⟩,Or.inr ⟨_,hl,hu⟩⟩

theorem inside_sheet (h : ℝ) : inside squareTiles h ⊆ sheet h := by
  intro z hz
  cases z with
  | b _ _ | u _ _ _ | l _ _ _ => exact Or.inl hz
  | e i d y =>
    change d ∈ Set.Icc 0 h ∧ eMark (mate i) y at hz
    refine ⟨hz.1,?_⟩
    have := hz.2
    unfold eMark at this; unfold eIncl
    split at this <;> simp only [*] <;> exact ⟨this.1.le,this.2.le⟩
  | f i x d =>
    change fMark i x ∧ d ∈ Set.Icc 0 h at hz
    refine ⟨?_,hz.2⟩
    have := hz.1
    unfold fMark at this; unfold fIncl
    split at this <;> simp only [*] <;> exact ⟨this.1.le,this.2.le⟩

end Prism
