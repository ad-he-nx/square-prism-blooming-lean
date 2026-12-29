module

public import Prism.Sweep
public import Prism.Validation

/-! The two cap decompositions have total signed multiplicity one on
the open square. Every internal interface cancels with its reverse. -/
@[expose] public noncomputable section
namespace Prism.Poly

theorem crossing_swap (e : Segment) (z : plane) :
    crossing e.swap z = -crossing e z := by
  have he : (val e.1.2 - val e.2.2)*side e.swap z = (val e.2.2 - val e.1.2)*side e z := by
    simp only [side,Prod.fst_swap,Prod.snd_swap]
    ring
  simp only [crossing,Prod.fst_swap,Prod.snd_swap,he]
  split <;> ring

theorem score_append (es fs : List Segment) (z : plane) :
    score (es ++ fs) z = score es z + score fs z := by
  simp [score]

theorem score_backwards (es : List Segment) (z : plane) :
    score (backwards es) z = -score es z := by
  simp only [score,backwards,List.map_map,List.map_reverse,List.sum_reverse,
    Function.comp_def,crossing_swap]
  induction es with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

def border : Polygon := [O,(edgeE odd₀).2,V,(edgeE even₁).2,P,(edgeE odd₁).2,W,(edgeE even₀).2]

theorem border_edges : edgeList border =
    [edgeE odd₀] ++ [edgeF odd₀] ++ [edgeE even₁] ++ [edgeF even₁] ++
    [edgeE odd₁] ++ [edgeF odd₁] ++ [edgeE even₀] ++ [edgeF even₀] := by
  decide +kernel

theorem border_one {z : plane} (hz : square z) : winding border z = 1 := by
  have h : Rect.holds ⟨0,scale,0,scale⟩ z := by
    norm_num [Rect.holds, val, scale]
    exact hz
  exact (Rect.subset_inside (p := border) (by decide +kernel) h).2

theorem totalLower {z : plane} (hz : square z) :
    winding root z + winding (L even₀) z + winding (L odd₀) z +
    winding (L even₁) z + winding (L odd₁) z = 1 := by
  rw [← border_one hz]
  change score (edgeList root) z + score (edgeList (L even₀)) z + score (edgeList (L odd₀)) z +
    score (edgeList (L even₁)) z + score (edgeList (L odd₁)) z = score (edgeList border) z
  rw [root_edges,border_edges,lower_edges,lower_edges,lower_edges,lower_edges]
  simp only [even₀,even₁,odd₀,odd₁,Bool.false_eq_true,ite_true,ite_false,score_append,score_backwards]
  ring

theorem totalUpper {z : plane} (hz : square z) :
    winding (U even₀) z + winding (U odd₀) z +
    winding (U even₁) z + winding (U odd₁) z = 1 := by
  rw [← border_one hz]
  change score (edgeList (U (false,false))) z + score (edgeList (U (false,true))) z +
    score (edgeList (U (true,false))) z + score (edgeList (U (true,true))) z =
      score (edgeList border) z
  rw [border_edges,upper_even_edges,upper_even_edges,upper_odd_edges,upper_odd_edges]
  simp only [even₀,even₁,odd₀,odd₁,Bool.false_eq_true,ite_true,ite_false,score_append,score_backwards]
  ring

end Prism.Poly
