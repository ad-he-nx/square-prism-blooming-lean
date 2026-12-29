module

public import Prism.PanelComponents
public import Prism.DiskBasic
public import Mathlib.Tactic.FinCases

/-! Ear triangles, oriented determinants and barycentric coordinates.
The local data use grid integers. Their geometric interpretation is over ℝ. -/
@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

structure Ear where
  a : Vertex
  b : Vertex
  c : Vertex
  deriving DecidableEq, Repr

def det (e : Segment) (a : Vertex) : ℤ :=
  ((e.1.1:ℤ)-a.1)*((e.2.2:ℤ)-a.2) - ((e.2.1:ℤ)-a.1)*((e.1.2:ℤ)-a.2)

theorem det_real (e : Segment) (a : Vertex) :
    side e (point a) = (det e a:ℝ) / (scale:ℝ)^2 := by
  simp only [point,side,val,det]
  push_cast
  ring

theorem det_lt {e : Segment} {a : Vertex} (h : 0 < det e a) : 0 < side e (point a) := by
  rw [det_real]
  exact div_pos (by exact_mod_cast h) (by unfold scale; positivity)

theorem det_le {e : Segment} {a : Vertex} (h : 0 ≤ det e a) : 0 ≤ side e (point a) := by
  rw [det_real]
  exact div_nonneg (by exact_mod_cast h) (by positivity)

theorem det_gt {e : Segment} {a : Vertex} (h : det e a < 0) : side e (point a) < 0 := by
  rw [det_real]
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) (by unfold scale; positivity)

theorem det_ge {e : Segment} {a : Vertex} (h : det e a ≤ 0) : side e (point a) ≤ 0 := by
  rw [det_real]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)

namespace Ear

def polygon (t : Ear) : Polygon := [t.a,t.b,t.c]
def base (t : Ear) : Segment := (t.a,t.c)
def first (t : Ear) : Segment := (t.a,t.b)
def last (t : Ear) : Segment := (t.b,t.c)
def vertices (t : Ear) (i : Fin 3) : plane :=
  if i = 0 then point t.a else if i = 1 then point t.b else point t.c

def hull (t : Ear) : Set plane := convexHull ℝ (range t.vertices)
def mix (t : Ear) (u v w : ℝ) : plane :=
  (u*val t.a.1 + v*val t.b.1 + w*val t.c.1,
   u*val t.a.2 + v*val t.b.2 + w*val t.c.2)
def bary (t : Ear) (z : plane) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧ z=t.mix u v w

def area (t : Ear) : ℝ := side t.first (point t.c)

def positive (t : Ear) : Bool := 0 < det t.first t.c

variable {z : plane} {u v w : ℝ} {t : Ear}

theorem area_pos (h : t.positive = true) : 0 < t.area := det_lt (of_decide_eq_true h)

theorem edge_list (t : Ear) : edgeList t.polygon = [t.first,t.last,t.base.swap] := rfl

theorem hull_compact (t : Ear) : IsCompact t.hull :=
  (finite_range _).isCompact_convexHull ℝ

theorem hull_convex (t : Ear) : Convex ℝ t.hull := convex_convexHull _ _

theorem mix_in (t : Ear) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hh : u+v+w=1) : t.mix u v w ∈ t.hull := by
  let W : Fin 3 → ℝ := fun i => if i=0 then u else if i=1 then v else w
  have hw₀ : ∀ i ∈ Finset.univ, 0 ≤ W i := by
    intro i _
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have hw₁ : ∑ i, W i = 1 := by rw [Fin.sum_univ_three]; exact hh
  have h := t.hull_convex.sum_mem hw₀ hw₁
    (z := t.vertices) (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  rw [Fin.sum_univ_three] at h
  exact h

theorem hull_bary (ht : z ∈ t.hull) : t.bary z := by
  have ha : t.bary (point t.a) := ⟨1,0,0,zero_le_one,le_rfl,le_rfl,by norm_num,by simp [point,mix]⟩
  have hb : t.bary (point t.b) := ⟨0,1,0,le_rfl,zero_le_one,le_rfl,by norm_num,by simp [point,mix]⟩
  have hc : t.bary (point t.c) := ⟨0,0,1,le_rfl,le_rfl,zero_le_one,by norm_num,by simp [point,mix]⟩
  have hsub : range t.vertices ⊆ {w | t.bary w} := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  suffices hh : Convex ℝ {w | t.bary w} from convexHull_min hsub hh ht
  rintro _ ⟨u,v,w,hu,hv,hw,h,rfl⟩ _ ⟨x,y,z,hx,hy,hz,h',rfl⟩ a b ha hb hab
  refine ⟨a*u+b*x,a*v+b*y,a*w+b*z,by positivity,by positivity,by positivity,?_,?_⟩
  · linear_combination a * h + b * h' + hab
  · ext <;> simp only [mix,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem bary_hull (h : t.bary z) : z ∈ t.hull := by
  obtain ⟨_,_,_,hu,hv,hw,hh,rfl⟩ := h
  exact mix_in t hu hv hw hh

theorem mix_side (t : Ear) (e : Segment) (h : u+v+w=1) :
    side e (t.mix u v w) =
      u*side e (point t.a) + v*side e (point t.b) + w*side e (point t.c) := by
  simp only [side,mix,point]
  linear_combination -(val e.1.1 * val e.2.2 - val e.2.1 * val e.1.2) * h

theorem mix_first (t : Ear) (h : u+v+w=1) :
    side t.first (t.mix u v w) = w*t.area := by
  rw [mix_side _ _ h]
  have ha : side t.first (point t.a) = 0 := on_zero (left_end _)
  have hb : side t.first (point t.b) = 0 := on_zero (right_end _)
  rw [ha,hb,mul_zero,mul_zero,zero_add,zero_add]
  rfl

theorem mix_last (t : Ear) (h : u+v+w=1) :
    side t.last (t.mix u v w) = u*t.area := by
  rw [mix_side _ _ h]
  have hb : side t.last (point t.b) = 0 := on_zero (left_end _)
  have hc : side t.last (point t.c) = 0 := on_zero (right_end _)
  rw [hb,hc,mul_zero,mul_zero,add_zero,add_zero]
  simp only [side,area,first,last,point]
  ring

theorem mix_base (t : Ear) (h : u+v+w=1) :
    side t.base.swap (t.mix u v w) = v*t.area := by
  rw [mix_side _ _ h]
  have ha : side t.base.swap (point t.a) = 0 := on_zero (right_end _)
  have hc : side t.base.swap (point t.c) = 0 := on_zero (left_end _)
  rw [ha,hc,mul_zero,mul_zero,zero_add,add_zero]
  simp only [side,area,first,base,point,Prod.fst_swap,Prod.snd_swap]
  ring

theorem nonneg_sides (ht : t.positive = true) (h : z ∈ t.hull) :
    0 ≤ side t.first z ∧ 0 ≤ side t.last z ∧ 0 ≤ side t.base.swap z := by
  obtain ⟨_,_,_,hu,hv,hw,hh,rfl⟩ := hull_bary h
  have ha := (area_pos ht).le
  rw [mix_first _ hh,mix_last _ hh,mix_base _ hh]
  exact ⟨mul_nonneg hw ha,mul_nonneg hu ha,mul_nonneg hv ha⟩

theorem hull_of_sides (ht : t.positive = true)
    (h₁ : 0 ≤ side t.first z) (h₂ : 0 ≤ side t.last z) (h₃ : 0 ≤ side t.base.swap z) :
    z ∈ t.hull := by
  have ha := area_pos ht
  apply bary_hull
  refine ⟨_,_,_,div_nonneg h₂ ha.le,div_nonneg h₃ ha.le,div_nonneg h₁ ha.le,?_,?_⟩
  · field_simp
    simp only [side,area,first,last,base,point,Prod.fst_swap,Prod.snd_swap]
    ring
  · ext <;> simp only [mix] <;> field_simp <;>
      simp only [side,area,first,last,base,point,Prod.fst_swap,Prod.snd_swap] <;> ring

theorem side_cont (e : Segment) : Continuous (side e) := by unfold side; fun_prop

theorem interior_of_sides (ht : t.positive = true)
    (h₁ : 0 < side t.first z) (h₂ : 0 < side t.last z) (h₃ : 0 < side t.base.swap z) :
    z ∈ interior t.hull := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [continuousAt_const.eventually_lt (side_cont t.first).continuousAt h₁,
    continuousAt_const.eventually_lt (side_cont t.last).continuousAt h₂,
    continuousAt_const.eventually_lt (side_cont t.base.swap).continuousAt h₃] with x hx hy hz
  exact hull_of_sides ht hx.le hy.le hz.le

theorem interior_nonempty (ht : t.positive = true) : (interior t.hull).Nonempty := by
  have h : (1/3:ℝ) + 1/3 + 1/3 = 1 := by norm_num
  have ha := mul_pos (show (0:ℝ)<1/3 by norm_num) (area_pos ht)
  refine ⟨t.mix (1/3) (1/3) (1/3), interior_of_sides ht ?_ ?_ ?_⟩
  · rwa [mix_first _ h]
  · rwa [mix_last _ h]
  · rwa [mix_base _ h]

end Ear
end Prism.Poly
