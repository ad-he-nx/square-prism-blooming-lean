module

public import Prism.Anchors
public import Prism.Attach
public import Prism.Realization

/-! A chart for each of the seventeen closed plates. These need only
contain a small open box in their own two material coordinates. -/
@[expose] public noncomputable section
namespace Prism.Material
open Set Poly Panel

inductive Plate where
  | b
  | e (i : Side)
  | u (i : Side)
  | f (i : Side)
  | l (i : Side)

def Plate.atXY : Plate → ℝ → ℝ → Label
  | .b => .b
  | .e i => .e i
  | .u i => .u i
  | .f i => .f i
  | .l i => .l i

def Plate.domain (p : Plate) (h x y : ℝ) : Prop := p.atXY x y ∈ sheet h

private theorem edge_box (i : Side) :
    ∃ a b, a < b ∧ ∀ x ∈ Ioo a b, eIncl i x := by
  rcases i with ⟨c,d⟩
  cases d
  · exact ⟨3/20,1,by norm_num,fun _ hx => ⟨hx.1.le,hx.2.le⟩⟩
  · exact ⟨0,3/40,by norm_num,fun _ hx => ⟨hx.1.le,hx.2.le⟩⟩

private theorem leaf_box (i : Side) :
    ∃ a b, a < b ∧ ∀ x ∈ Ioo a b, fIncl i x := by
  rcases i with ⟨c,d⟩
  cases d
  · exact ⟨0,3/20,by norm_num,fun _ hx => ⟨hx.1.le,hx.2.le⟩⟩
  · exact ⟨3/40,1,by norm_num,fun _ hx => ⟨hx.1.le,hx.2.le⟩⟩

private theorem box_x {x a : ℝ} (hx : x ∈ Ioo (a-0.005) (a+0.005)) :
    |x-a| ≤ 0.005 := by
  rw [abs_le]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem anchors {h : ℝ} (hh : 0 < h) (p : Plate) : Nonempty (Triangle (p.domain h)) := by
  cases p with
  | b =>
    let i : Side := (false,true)
    apply anchors_of_box (show E i-0.005 < E i+0.005 by linarith)
      (show 0 < 0.037*S^2 by norm_num [S])
    intro x hx y hy
    exact Or.inl (squarePatches.baseE i x y (box_x hx) hy.1 hy.2)
  | u i =>
    apply anchors_of_box (show F-0.005 < F+0.005 by linarith)
      (show 0 < 0.037*S^2 by norm_num [S])
    intro x hx y hy
    exact Or.inl (squarePatches.parentF i x y (box_x hx) hy.1 hy.2)
  | l i =>
    apply anchors_of_box (show F-0.005 < F+0.005 by linarith)
      (show (0:ℝ) < 0.018 by norm_num)
    intro x hx y hy
    exact Or.inl (squarePatches.leafF i x y (box_x hx) hy.1 hy.2.le)
  | e i =>
    obtain ⟨a,b,hab,hs⟩ := edge_box (mate i)
    apply anchors_of_box hh hab
    intro x hx y hy
    exact ⟨⟨hx.1.le,hx.2.le⟩,hs y hy⟩
  | f i =>
    obtain ⟨a,b,hab,hs⟩ := leaf_box i
    apply anchors_of_box hab hh
    intro x hx y hy
    exact ⟨hs x hx,⟨hy.1.le,hy.2.le⟩⟩

def anchor {h : ℝ} (hh : 0 < h) (p : Plate) := Classical.choice (anchors hh p)

theorem two_e (i : Side) : ∃ a b, a ≠ b ∧ eIncl i a ∧ eIncl i b := by
  obtain ⟨a,b,hab,hs⟩ := edge_box i
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  exact ⟨x,y,hy.ne,hs _ ⟨hx,hx'⟩,hs _ ⟨hx.trans hy,hy'⟩⟩

theorem two_f (i : Side) : ∃ a b, a ≠ b ∧ fIncl i a ∧ fIncl i b := by
  obtain ⟨a,b,hab,hs⟩ := leaf_box i
  obtain ⟨x,hx,hx'⟩ := exists_between hab
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  exact ⟨x,y,hy.ne,hs _ ⟨hx,hx'⟩,hs _ ⟨hx.trans hy,hy'⟩⟩

end Prism.Material
