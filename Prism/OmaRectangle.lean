module

public import Prism.OmaDefs
public import Mathlib.Analysis.Convex.Combination

/-! A nondegenerate closed rectangle is the union of two triangles with
nonempty interiors. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly

def Tri (D : Set plane) : Prop :=
  ∃ s : Finset (Fin 3 → ℝ × ℝ), D = ⋃ v ∈ s, convexHull ℝ (range v) ∧
    ∀ v ∈ s, (interior (convexHull ℝ (range v))).Nonempty

namespace Rectangle

def corner (a b c d : ℝ) : Fin 3 → plane := ![(a,c),(b,c),(a,d)]

theorem in_corner {a b c d x y : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hx : 0 ≤ (x-a)/(b-a)) (hy : 0 ≤ (y-c)/(d-c))
    (hxy : (x-a)/(b-a)+(y-c)/(d-c) ≤ 1) :
    (x,y) ∈ convexHull ℝ (range (corner a b c d)) := by
  let s := (x-a)/(b-a)
  let t := (y-c)/(d-c)
  let w : Fin 3 → ℝ := ![1-s-t,s,t]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · change 0 ≤ 1-(x-a)/(b-a)-(y-c)/(d-c)
      linarith
    · exact hx
    · exact hy
  have hw' : ∑ i, w i = 1 := by rw [Fin.sum_univ_three]; change 1-s-t+s+t=1; ring
  have hm := (convex_convexHull ℝ (range (corner a b c d))).sum_mem
    (z:=corner a b c d) hw hw' (fun i _ => subset_convexHull _ _ (mem_range_self i))
  have hs : s*(b-a) = x-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  have ht : t*(d-c) = y-c := div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.symm)
  rw [Fin.sum_univ_three] at hm
  have he : (1-s-t) • ((a,c) : plane) + s • (b,c) + t • (a,d) = (x,y) := by
    change ((1-s-t)*a+s*b+t*a,(1-s-t)*c+s*c+t*d) = (x,y)
    exact Prod.ext (by dsimp; linear_combination hs) (by dsimp; linear_combination ht)
  rw [← he]
  exact hm

theorem corner_open {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    (interior (convexHull ℝ (range (corner a b c d)))).Nonempty := by
  let s := fun z : plane => (z.1-a)/(b-a)
  let t := fun z : plane => (z.2-c)/(d-c)
  let W := {z | 0 < s z ∧ 0 < t z ∧ s z + t z < 1}
  have hs : Continuous s := (continuous_fst.sub continuous_const).div_const _
  have ht : Continuous t := (continuous_snd.sub continuous_const).div_const _
  have ho : IsOpen W := (isOpen_lt (continuous_const (y:=(0:ℝ))) hs).inter
    ((isOpen_lt (continuous_const (y:=(0:ℝ))) ht).inter (isOpen_lt (hs.add ht) (continuous_const (y:=(1:ℝ)))))
  have hin : W ⊆ convexHull ℝ (range (corner a b c d)) :=
    fun z hz => in_corner (x:=z.1) (y:=z.2) hab hcd hz.1.le hz.2.1.le hz.2.2.le
  let q := (a+(b-a)/4,c+(d-c)/4)
  have hs' : s q = 1/4 := by
    change (a+(b-a)/4-a)/(b-a)=1/4
    apply (div_eq_iff (sub_ne_zero.mpr hab.symm)).mpr
    ring
  have ht' : t q = 1/4 := by
    change (c+(d-c)/4-c)/(d-c)=1/4
    apply (div_eq_iff (sub_ne_zero.mpr hcd.symm)).mpr
    ring
  refine ⟨q,interior_maximal hin ho ?_⟩
  change 0 < s q ∧ 0 < t q ∧ s q + t q < 1
  rw [hs',ht']
  norm_num

theorem corner_sub {a b c d : ℝ} {D : Set plane}
    (hc : Convex ℝ D) (h₁ : (a,c) ∈ D) (h₂ : (b,c) ∈ D) (h₃ : (a,d) ∈ D) :
    convexHull ℝ (range (corner a b c d)) ⊆ D := by
  apply convexHull_min _ hc
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

theorem reverse_coord {a b : ℝ} (hab : a < b) (x : ℝ) :
    (x-b)/(a-b) = 1-(x-a)/(b-a) := by
  have ha := sub_ne_zero.mpr hab.ne
  have hb := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

theorem cover {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Icc a b ×ˢ Icc c d =
      convexHull ℝ (range (corner a b c d)) ∪ convexHull ℝ (range (corner b a d c)) := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hc := left_mem_Icc.mpr hcd.le
  have hd := right_mem_Icc.mpr hcd.le
  have hv : Convex ℝ (Icc a b ×ˢ Icc c d) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine Set.Subset.antisymm ?_ (union_subset
    (corner_sub hv ⟨ha,hc⟩ ⟨hb,hc⟩ ⟨ha,hd⟩)
    (corner_sub hv ⟨hb,hd⟩ ⟨ha,hd⟩ ⟨hb,hc⟩))
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ Icc a b at hx
  change y ∈ Icc c d at hy
  rcases le_total ((x-a)/(b-a)+(y-c)/(d-c)) 1 with h|h
  · exact Or.inl (in_corner hab.ne hcd.ne
      (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le))
      (div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hcd.le)) h)
  · refine Or.inr (in_corner hab.ne' hcd.ne'
      (div_nonneg_of_nonpos (sub_nonpos.mpr hx.2) (sub_nonpos.mpr hab.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hy.2) (sub_nonpos.mpr hcd.le)) ?_)
    rw [reverse_coord hab,reverse_coord hcd]
    linarith

end Rectangle

theorem tri_rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Tri (Icc a b ×ˢ Icc c d) := by
  classical
  refine ⟨{Rectangle.corner a b c d,Rectangle.corner b a d c},?_,?_⟩
  · simp [Rectangle.cover hab hcd]
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Rectangle.corner_open hab.ne hcd.ne
    · exact Rectangle.corner_open hab.ne' hcd.ne'

end Prism.Oma
