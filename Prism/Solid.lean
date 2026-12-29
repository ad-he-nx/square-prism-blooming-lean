module

public import Prism.Base
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Tauto

/-! The convex polyhedron before cutting. Its six closed faces include
their common edges. The lateral rectangles use the same material charts
as the two horizontal faces. -/
@[expose] public noncomputable section
namespace Prism.Solid
open Set

def box (h : ℝ) : Set Pt := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 h)

def vertices (h : ℝ) : Set Pt := {0,1} ×ˢ ({0,1} ×ˢ {0,h})

def face (z : ℝ) : Set Pt := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ {z})

def sideRect (h : ℝ) (i : Side) : Set Pt :=
  {p | ∃ x ∈ Icc (0:ℝ) 1, ∃ z ∈ Icc (0:ℝ) h, p = ((G i x 0).1,(G i x 0).2,z)}

theorem vertices_finite (h : ℝ) : (vertices h).Finite := by
  have two : ∀ a : ℝ, ({0,a} : Set ℝ).Finite := fun a => (finite_singleton a).insert 0
  exact (two 1).prod ((two 1).prod (two h))

theorem vertices_eight {h : ℝ} (hh : 0 < h) : (vertices h).ncard = 8 := by
  rw [vertices,ncard_prod,ncard_prod,ncard_pair zero_ne_one,ncard_pair hh.ne]

theorem extreme_eq {h : ℝ} (hh : 0 < h) : (box h).extremePoints ℝ = vertices h := by
  rw [box,extremePoints_prod,extremePoints_prod,extremePoints_Icc zero_le_one,
    extremePoints_Icc hh.le]
  rfl

theorem hull_eq {h : ℝ} (hh : 0 < h) : convexHull ℝ (vertices h) = box h := by
  rw [vertices,convexHull_prod,convexHull_prod,convexHull_pair,convexHull_pair,
    segment_eq_Icc zero_le_one,segment_eq_Icc hh.le]
  rfl

theorem interior_eq (h : ℝ) :
    interior (box h) = Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 h) := by
  rw [box,interior_prod_eq,interior_prod_eq,interior_Icc,interior_Icc]

theorem interior_nonempty {h : ℝ} (hh : 0 < h) : (interior (box h)).Nonempty := by
  rw [interior_eq]
  have u := nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)
  exact u.prod (u.prod (nonempty_Ioo.mpr hh))

private theorem reflect {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem mem_sides {h x y z : ℝ} :
    (x,y,z) ∈ ⋃ i : Side, sideRect h i ↔
      (x ∈ Icc (0:ℝ) 1 ∧ y ∈ ({0,1}:Set ℝ) ∧ z ∈ Icc 0 h) ∨
      (x ∈ ({0,1}:Set ℝ) ∧ y ∈ Icc (0:ℝ) 1 ∧ z ∈ Icc 0 h) := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨a,b⟩,u,hu,v,hv,e⟩
    obtain ⟨rfl,e₂⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e₂
    cases a <;> cases b <;> simp [G,hu,hv,reflect hu]
  · rintro (⟨hx,hy,hz⟩|⟨hx,hy,hz⟩)
    · rcases hy with h0|h1
      · exact ⟨(false,true),x,hx,z,hz,by simp [G,h0]⟩
      · have hy' : y = 1 := h1
        exact ⟨(true,true),1-x,reflect hx,z,hz,by simp [G,hy']⟩
    · rcases hx with h0|h1
      · exact ⟨(false,false),y,hy,z,hz,by simp [G,h0]⟩
      · have hx' : x = 1 := h1
        exact ⟨(true,false),1-y,reflect hy,z,hz,by simp [G,hx']⟩

theorem boundary_eq {h : ℝ} (hh : 0 < h) :
    frontier (box h) = face 0 ∪ face h ∪ ⋃ i : Side, sideRect h i := by
  rw [box,frontier_prod_eq,frontier_prod_eq,closure_prod_eq,frontier_Icc hh.le,
    frontier_Icc zero_le_one,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq]
  apply Set.ext
  rintro ⟨x,y,z⟩
  simp only [mem_union,mem_sides,face,mem_prod,mem_insert_iff,mem_singleton_iff]
  tauto

structure Certified (h : ℝ) : Prop where
  pos : 0 < h
  finite : (vertices h).Finite
  eight : (vertices h).ncard = 8
  extreme : (box h).extremePoints ℝ = vertices h
  hull : convexHull ℝ (vertices h) = box h
  interior_nonempty : (interior (box h)).Nonempty
  boundary : frontier (box h) = face 0 ∪ face h ∪ ⋃ i : Side, sideRect h i

theorem solid {h : ℝ} (hh : 0 < h) : Certified h :=
  ⟨hh, vertices_finite h, vertices_eight hh, extreme_eq hh, hull_eq hh, interior_nonempty hh, boundary_eq hh⟩

end Prism.Solid
