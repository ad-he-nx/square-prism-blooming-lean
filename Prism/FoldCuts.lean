module

public import Prism.Folded

/-! The seven cap arcs and the eight vertical segments of the cut.
The proof treats the closed segments, including all junctures. -/
@[expose] public noncomputable section
namespace Prism
open Poly Set

/-- The actual cuts in the initially folded prism. -/
def cutTrace (h : ℝ) : Set Pt := {p |
  (p.Z = 0 ∧ ∃ i : Side, (p.X,p.Y) ∈ support (lowerArc i)) ∨
  (p.Z = h ∧ ((p.X,p.Y) ∈ support spine ∨ ∃ b : Bool, (p.X,p.Y) ∈ support (upperArc b))) ∨
  (p.Z ∈ Icc 0 h ∧ ∃ v ∈ visits, (p.X,p.Y) = point v)}

namespace Folded

def visited (z : plane) := ∃ v ∈ visits, z = point v

theorem visit_iff (z : plane) : visited z ↔
    ∃ i : Side, ∃ x : ℝ, (x = 0 ∨ x = 1 ∨ x = splitMark i) ∧ z = G i x 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simp only [visits,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨even₀,0,Or.inl rfl,by norm_num [O,even₀,point,val,G]⟩
    · exact ⟨even₀,_,Or.inr (Or.inr rfl),(rim_endpoints even₀).2.2.1⟩
    · exact ⟨odd₀,_,Or.inr (Or.inr rfl),(rim_endpoints odd₀).2.2.1⟩
    · exact ⟨odd₀,1,Or.inr (Or.inl rfl),by norm_num [V,odd₀,point,val,G,scale]⟩
    · exact ⟨even₀,1,Or.inr (Or.inl rfl),by norm_num [W,even₀,point,val,G,scale]⟩
    · exact ⟨odd₁,_,Or.inr (Or.inr rfl),(rim_endpoints odd₁).2.2.1⟩
    · exact ⟨even₁,_,Or.inr (Or.inr rfl),(rim_endpoints even₁).2.2.1⟩
    · exact ⟨even₁,0,Or.inl rfl,by norm_num [P,even₁,point,val,G,scale]⟩
  · rintro ⟨i,x,hx,rfl⟩
    rcases hx with rfl|rfl|rfl
    · rcases i with ⟨a,b⟩
      cases a
      · exact ⟨O,by simp [visits],by cases b <;> norm_num [O,G,point,val]⟩
      · exact ⟨P,by simp [visits],by cases b <;> norm_num [P,G,point,val,scale]⟩
    · rcases i with ⟨a,b⟩
      cases a <;> cases b
      · exact ⟨W,by simp [visits],by norm_num [W,G,point,val,scale]⟩
      · exact ⟨V,by simp [visits],by norm_num [V,G,point,val,scale]⟩
      · exact ⟨V,by simp [visits],by norm_num [V,G,point,val,scale]⟩
      · exact ⟨W,by simp [visits],by norm_num [W,G,point,val,scale]⟩
    · refine ⟨(edgeF i).1,?_,(rim_endpoints i).2.2.1.symm⟩
      rcases i with ⟨a,b⟩
      cases a <;> cases b <;> simp [visits,odd₀,even₀,odd₁,even₁]

theorem square_free {z : plane} (hz : square z) : ¬ visited z := by
  intro hv
  obtain ⟨i,x,_,rfl⟩ := (visit_iff _).mp hv
  exact rim_not_open i x hz

theorem mark_free {i : Side} {a : Bool} {x : ℝ} (hm : stripMark i a x) :
    ¬ visited (G i x 0) := by
  intro hv
  obtain ⟨j,y,hy,eq⟩ := (visit_iff _).mp hv
  obtain ⟨rfl,rfl⟩ := same_side hm eq
  obtain ⟨a,b,c⟩ := mark_range hm
  exact hy.elim a.ne' (fun h => h.elim b.ne c)

theorem free_mark {i : Side} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hv : ¬ visited (G i x 0)) :
    ∃ a : Bool, stripMark i a x := by
  have hn : ¬ (x = 0 ∨ x = 1 ∨ x = splitMark i) :=
    fun h => hv ((visit_iff _).mpr ⟨i,x,h,rfl⟩)
  obtain ⟨a,ha⟩ := strip_covered i hx
  refine ⟨a,?_⟩
  rcases i with ⟨b,c⟩
  cases a <;> cases c <;>
    simp only [stripMark,stripIncl,eMark,eIncl,fMark,fIncl,Bool.false_eq_true,ite_true,ite_false] at * <;>
    grind

theorem stop_range {i : Side} {x : ℝ} (h : x = 0 ∨ x = 1 ∨ x = splitMark i) :
    x ∈ Icc (0:ℝ) 1 := by
  rcases h with rfl|rfl|rfl
  · exact left_mem_Icc.mpr zero_le_one
  · exact right_mem_Icc.mpr zero_le_one
  · unfold splitMark; split <;> norm_num

theorem cut_lower_grid {i : Side} {z : plane} (hz : z ∈ support (lowerArc i)) : gridBox z := by
  obtain ⟨e,he,ho⟩ := hz
  refine panel_gridBox (leaf_face i) (Or.inr ⟨e,?_,ho⟩)
  rw [lower_edges]
  split <;> simp only [List.mem_append,he,or_true,true_or]

theorem cut_upper_grid {z : plane}
    (hz : z ∈ support spine ∨ ∃ b : Bool, z ∈ support (upperArc b)) : gridBox z := by
  rcases hz with ⟨e,he,ho⟩|⟨b,e,he,ho⟩
  · refine panel_gridBox (upper_face (false,true)) (Or.inr ⟨e,?_,ho⟩)
    rw [upper_odd_edges]
    simp only [Bool.false_eq_true,ite_false,List.mem_append,he,true_or]
  · refine panel_gridBox (upper_face (b,false)) (Or.inr ⟨e,?_,ho⟩)
    rw [upper_even_edges]
    simp only [List.mem_append,he,or_true,true_or]

end Folded
open Folded

theorem cut_on_boundary {h : ℝ} (hh : 0 < h) : cutTrace h ⊆ frontier (Solid.box h) := by
  rw [Solid.boundary_eq hh]
  rintro ⟨x,y,d⟩ (⟨he,i,hi⟩|⟨he,ha⟩|⟨hd,hv⟩)
  · exact Or.inl (Or.inl (face_eq.mpr ⟨cut_lower_grid hi,he⟩))
  · exact Or.inl (Or.inr (face_eq.mpr ⟨cut_upper_grid ha,he⟩))
  · obtain ⟨i,u,hu,eq⟩ := (visit_iff (x,y)).mp hv
    have H := congrArg (fun z => level z d) eq
    exact Or.inr (mem_iUnion.mpr ⟨i,u,stop_range hu,d,hd,H⟩)

end Prism
