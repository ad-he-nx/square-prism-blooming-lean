module

public import Prism.Polyline

/-! A single simple arc in space follows the entire cut, alternating
between the cap chains and the eight vertical segments. -/

@[expose] public noncomputable section
namespace Prism.Polyline

open Poly Set

def liftEdge (d : ℕ) (e : Segment) : Link := ((e.1,d),(e.2,d))
def level (d : ℕ) (p : Polygon) (back : Bool) : List Link :=
  (if back then backwards (chain p) else chain p).map (liftEdge d)

def rod (v : Vertex) (down : Bool) : Link :=
  if down then ((v,scale),(v,0)) else ((v,0),(v,scale))

def routeTail : List Link :=
  level 0 (lowerArc even₀) false ++ [rod (edgeF even₀).1 false] ++
  level scale (upperArc false) true ++ [rod (edgeF odd₀).1 true] ++
  level 0 (lowerArc odd₀) true ++ [rod V false] ++
  level scale spine false ++ [rod W true] ++
  level 0 (lowerArc odd₁) false ++ [rod (edgeF odd₁).1 false] ++
  level scale (upperArc true) false ++ [rod (edgeF even₁).1 true] ++
  level 0 (lowerArc even₁) true ++ [rod P false]

def route := rod O true :: routeTail

def lowLinks : List Link :=
  level 0 (lowerArc even₀) false ++ level 0 (lowerArc odd₀) true ++
  level 0 (lowerArc even₁) true ++ level 0 (lowerArc odd₁) false

def highLinks : List Link :=
  level scale spine false ++ (level scale (upperArc false) true ++ level scale (upperArc true) false)

def verticals : List Link :=
  visits.map (fun v => rod v ([O,(edgeF odd₀).1,W,(edgeF even₁).1].contains v))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem route_cert : cert route = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem route_sorted : route.Perm (lowLinks ++ highLinks ++ verticals) := by decide +kernel

set_option maxRecDepth 8192 in
theorem route_end : (route.getLast (by simp [route])).2 = (P,scale) := by decide +kernel

theorem span_perm {es fs : List Link} (h : es.Perm fs) (d : ℝ) : span d es = span d fs := by
  ext x
  simp only [span,mem_ofPred_eq,h.mem_iff]

theorem span_append (es fs : List Link) (h : ℝ) (x : Pt) :
    x ∈ span h (es ++ fs) ↔ x ∈ span h es ∨ x ∈ span h fs := by
  constructor
  · rintro ⟨e,he,hx⟩
    exact (List.mem_append.mp he).imp (fun h => ⟨e,h,hx⟩) (fun h => ⟨e,h,hx⟩)
  · rintro (⟨e,he,hx⟩|⟨e,he,hx⟩)
    · exact ⟨e,List.mem_append_left _ he,hx⟩
    · exact ⟨e,List.mem_append_right _ he,hx⟩

theorem lift_eq (h : ℝ) (d : ℕ) (e : Segment) (u : ℝ) :
    run h (liftEdge d e) u = ((interp e u).1,(interp e u).2,h*val d) := by
  simp only [run,liftEdge,xy,xz,interp]
  congr 2
  ring

theorem level_span (h : ℝ) (d : ℕ) (p : Polygon) (b : Bool) (x : Pt) :
    x ∈ span h (level d p b) ↔ x.Z = h*val d ∧ (x.X,x.Y) ∈ support p := by
  let es := if b then backwards (chain p) else chain p
  have he : (x.X,x.Y) ∈ support p ↔ (x.X,x.Y) ∈ edgeSet es := by
    have hn : off es (x.X,x.Y) ↔ off (chain p) (x.X,x.Y) := by
      unfold es
      split
      · exact off_backwards
      exact Iff.rfl
    rw [←not_iff_not]
    rw [← off_chain,←hn]
    simp [edgeSet,off]
  rw [he]
  constructor
  · rintro ⟨f,hf,u,hu,rfl⟩
    obtain ⟨e,hE,hf'⟩ := List.mem_map.mp hf
    subst f
    rw [lift_eq]
    exact ⟨rfl,e,hE,u,hu.1,hu.2,rfl⟩
  · rintro ⟨hx,e,he,u,hu,hu',heq⟩
    refine ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,u,⟨hu,hu'⟩,?_⟩
    rw [lift_eq]
    change (x.X,x.Y) = interp e u at heq
    rw [←heq,←hx]
    rfl

theorem rod_value (h : ℝ) (v : Vertex) (b : Bool) (t : ℝ) :
    run h (rod v b) t = (val v.1,val v.2,h*(if b then 1-t else t)) := by
  cases b <;>
    norm_num [rod,run,interp,xy,xz,val,scale] <;> constructor <;> ring

theorem rod_mem {h : ℝ} (hh : 0 < h) (v : Vertex) (b : Bool) (x : Pt) :
    x ∈ run h (rod v b) '' Icc 0 1 ↔ x.Z ∈ Icc 0 h ∧ (x.X,x.Y) = point v := by
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    rw [rod_value]
    refine ⟨?_,rfl⟩
    change h*(if b then 1-t else t) ∈ Icc 0 h
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,mem_Icc] <;>
      constructor <;> nlinarith
  · rintro ⟨⟨hz,hz'⟩,hxy⟩
    have H : x.Z / h ∈ Icc 0 1 :=
      ⟨div_nonneg hz hh.le,(div_le_one hh).mpr hz'⟩
    have H' : (val v.1,val v.2,x.Z) = x :=
      Prod.ext (congrArg (fun z : plane => z.1) hxy.symm) (Prod.ext (congrArg (fun z : plane => z.2) hxy.symm) rfl)
    cases b
    · exact ⟨_,H,by rw [rod_value]; simpa [mul_div_cancel₀ _ hh.ne'] using H'⟩
    · refine ⟨1-x.Z/h,⟨sub_nonneg.mpr H.2,sub_le_self _ H.1⟩,?_⟩
      rw [rod_value]
      simpa [mul_div_cancel₀ _ hh.ne'] using H'

theorem vertical_span {h : ℝ} (hh : 0 < h) (x : Pt) :
    x ∈ span h verticals ↔ x.Z ∈ Icc 0 h ∧ ∃ v ∈ visits, (x.X,x.Y) = point v := by
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    rw [rod_mem hh] at hx
    exact ⟨hx.1,v,hv,hx.2⟩
  · rintro ⟨hz,v,hv,he⟩
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,(rod_mem hh _ _ _).mpr ⟨hz,he⟩⟩

theorem low_span (h : ℝ) (x : Pt) : x ∈ span h lowLinks ↔
    x.Z = 0 ∧ ∃ i : Side, (x.X,x.Y) ∈ support (lowerArc i) := by
  simp only [lowLinks,span_append,level_span,show val 0 = 0 by norm_num [val],mul_zero]
  constructor
  · rintro (((⟨hz,hm⟩|⟨hz,hm⟩)|⟨hz,hm⟩)|⟨hz,hm⟩)
    · exact ⟨hz,even₀,hm⟩
    · exact ⟨hz,odd₀,hm⟩
    · exact ⟨hz,even₁,hm⟩
    · exact ⟨hz,odd₁,hm⟩
  · rintro ⟨hz,⟨a,b⟩,hm⟩
    cases a <;> cases b
    · exact Or.inl (Or.inl (Or.inl ⟨hz,hm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hz,hm⟩))
    · exact Or.inl (Or.inr ⟨hz,hm⟩)
    · exact Or.inr ⟨hz,hm⟩

theorem high_span (h : ℝ) (x : Pt) : x ∈ span h highLinks ↔ x.Z = h ∧
    ((x.X,x.Y) ∈ support spine ∨ ∃ b : Bool, (x.X,x.Y) ∈ support (upperArc b)) := by
  simp only [highLinks,span_append,level_span,show val scale = 1 by norm_num [val,scale],mul_one]
  constructor
  · rintro (⟨hz,hm⟩|⟨hz,hm⟩|⟨hz,hm⟩)
    · exact ⟨hz,Or.inl hm⟩
    · exact ⟨hz,Or.inr ⟨false,hm⟩⟩
    · exact ⟨hz,Or.inr ⟨true,hm⟩⟩
  · rintro ⟨hz,h|⟨b,h⟩⟩
    · exact Or.inl ⟨hz,h⟩
    cases b
    · exact Or.inr (Or.inl ⟨hz,h⟩)
    exact Or.inr (Or.inr ⟨hz,h⟩)

theorem span_trace {h : ℝ} (hh : 0 < h) : span h route = cutTrace h := by
  rw [span_perm route_sorted]
  ext x
  rw [span_append,span_append,vertical_span hh,low_span,high_span,or_assoc]
  rfl

end Prism.Polyline

namespace Prism
open Polyline Poly Set

theorem cutTrace_arc {h : ℝ} (hh : 0 < h) :
    ∃ f : ℝ → Pt, Continuous f ∧ InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = cutTrace h ∧
      f 0 = (0,0,h) ∧ f 1 = (1,1,h) := by
  have H := arc (e := rod O true) (es := routeTail) hh route_cert
  change Arc (span h route) (loc h (O,scale)) (loc h (route.getLast (by simp [route])).2) at H
  rw [span_trace hh,route_end] at H
  norm_num [loc,O,P,val,scale] at H
  exact H

theorem cutTrace_vertices {h : ℝ} (hh : 0 < h) : Solid.vertices h ⊆ cutTrace h := by
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
  have hz' : z ∈ Icc 0 h := by
    rcases hz with h₀|h₁
    · rw [show z = 0 from h₀]
      exact left_mem_Icc.mpr hh.le
    · rw [show z = h from h₁]
      exact right_mem_Icc.mpr hh.le
  refine Or.inr (Or.inr ⟨hz',?_⟩)
  change ∃ v ∈ visits, (x,y) = point v
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨O,by simp [visits], by norm_num [point,O,val]⟩
  · exact ⟨W,by simp [visits], by norm_num [point,W,val,scale]⟩
  · exact ⟨V,by simp [visits], by norm_num [point,V,val,scale]⟩
  · exact ⟨P,by simp [visits], by norm_num [point,P,val,scale]⟩

end Prism
