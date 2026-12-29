module

public import Prism.Sheet

/-! A common coordinate system for the initially folded panels. Both
portions of each lateral rectangle are measured in height above the
lower square, even though the second strip is attached at the top. -/
@[expose] public noncomputable section
namespace Prism.Folded
open Set Poly

def chart (i : Side) (z : plane) := G i z.1 z.2
def level (z : plane) (d : ℝ) : Pt := (z.1,z.2,d)

theorem level_eq {z w : plane} {d e : ℝ} :
    level z d = level w e ↔ z = w ∧ d = e := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  simp only [level,Prod.mk.injEq,and_assoc]

theorem invert (i : Side) (x y : ℝ) : chart i (G i x y) = (x,y) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [chart,G]

theorem back (i : Side) (z : plane) : G i (chart i z).1 (chart i z).2 = z :=
  invert i z.1 z.2

theorem swap (i : Side) (x y : ℝ) : G (mate i) y x = G i x y := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem twice (i : Side) : mate (mate i) = i := by
  rcases i with ⟨a,b⟩
  cases b <;> rfl

/-- False denotes the strip between the root and a top panel.
True denotes the strip between a top panel and a bottom leaf. -/
def stripMark (i : Side) (a : Bool) (x : ℝ) := if a then fMark i x else eMark i x
def stripIncl (i : Side) (a : Bool) (x : ℝ) := if a then fIncl i x else eIncl i x
def foot (i : Side) (a : Bool) : Option Side := if a then some i else none
def head (i : Side) (a : Bool) : Side := if a then i else mate i

theorem mark_incl {i : Side} {a : Bool} {x : ℝ} (hm : stripMark i a x) : stripIncl i a x := by
  rcases i with ⟨b,c⟩
  cases a <;> cases c <;>
    simp only [stripMark,stripIncl,eMark,eIncl,fMark,fIncl,Bool.false_eq_true,ite_true,ite_false] at * <;>
    exact ⟨hm.1.le,hm.2.le⟩

theorem in_range {i : Side} {a : Bool} {x : ℝ} (hi : stripIncl i a x) :
    x ∈ Icc (0:ℝ) 1 := by
  apply (rim_partition i x).1.mp
  cases a
  · exact Or.inl hi
  · exact Or.inr hi

theorem mark_range {i : Side} {a : Bool} {x : ℝ} (hm : stripMark i a x) :
    0 < x ∧ x < 1 ∧ x ≠ splitMark i := by
  rcases i with ⟨b,c⟩
  cases a <;> cases c <;> norm_num [stripMark,eMark,fMark,splitMark] at * <;> grind

theorem strip_covered (i : Side) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ a : Bool, stripIncl i a x := by
  rcases (rim_partition i x).1.mpr hx with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem rim_not_open (i : Side) (u : ℝ) : ¬square (G i u 0) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [G,square]

theorem same_side {i j : Side} {a : Bool} {u v : ℝ}
    (hu : stripMark i a u) (he : G i u 0 = G j v 0) : i = j ∧ u = v := by
  obtain ⟨h0,h1,_⟩ := mark_range hu
  rcases i with ⟨b,c⟩
  rcases j with ⟨d,e⟩
  cases b <;> cases c <;> cases d <;> cases e <;> norm_num [G] at he <;> simp <;> grind

theorem same_strip {i j : Side} {a b : Bool} {u v : ℝ}
    (hu : stripMark i a u) (hv : stripIncl j b v) (he : G i u 0 = G j v 0) :
    i = j ∧ a = b ∧ u = v := by
  obtain ⟨rfl,rfl⟩ := same_side hu he
  refine ⟨rfl,?_,rfl⟩
  have hn := (mark_range hu).2.2
  have hi := mark_incl hu
  cases a <;> cases b
  · rfl
  · exact (hn ((rim_partition i u).2.mp ⟨hi,hv⟩)).elim
  · exact (hn ((rim_partition i u).2.mp ⟨hv,hi⟩)).elim
  · rfl

inductive Slot where
  | lower (j : Option Side) (z : plane)
  | upper (i : Side) (z : plane)
  | strip (i : Side) (a : Bool) (x d : ℝ)

namespace Slot

def label (h : ℝ) : Slot → Label
  | .lower none z => .b z.1 z.2
  | .lower (some i) z => .l i (chart i z).1 (chart i z).2
  | .upper i z => .u i (chart i z).1 (chart i z).2
  | .strip i false x d => .e (mate i) d x
  | .strip i true x d => .f i x (h-d)

def loc (h : ℝ) : Slot → Pt
  | .lower _ z => level z 0
  | .upper _ z => level z h
  | .strip i _ x d => level (G i x 0) d

def openAt (h : ℝ) : Slot → Prop
  | .lower j z => material (lowerPiece j) z
  | .upper i z => material (U i) z
  | .strip i a x d => stripMark i a x ∧ d ∈ Icc 0 h

def closedAt (h : ℝ) : Slot → Prop
  | .lower j z => panel (lowerPiece j) z
  | .upper i z => panel (U i) z
  | .strip i a x d => stripIncl i a x ∧ d ∈ Icc 0 h

theorem extend {h : ℝ} {w : Slot} (hw : w.openAt h) : w.closedAt h := by
  cases w with
  | lower j z => exact Or.inl hw
  | upper i z => exact Or.inl hw
  | strip i a x d => exact ⟨mark_incl hw.1,hw.2⟩

theorem encode (h : ℝ) (x : Label) : ∃ w : Slot, w.label h = x := by
  cases x with
  | b x y => exact ⟨.lower none (x,y),rfl⟩
  | u i x y => exact ⟨.upper i (G i x y),by rw [label,invert]⟩
  | l i x y => exact ⟨.lower (some i) (G i x y),by rw [label,invert]⟩
  | e i d y => exact ⟨.strip (mate i) false y d,by rw [label,twice]⟩
  | f i x d => exact ⟨.strip i true x (h-d),by rw [label,sub_sub_cancel]⟩

private theorem turn {h d : ℝ} : h-d ∈ Icc 0 h ↔ d ∈ Icc 0 h := by
  rw [mem_Icc,mem_Icc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem open_iff (h : ℝ) (w : Slot) : w.label h ∈ Prism.inside squareTiles h ↔ w.openAt h := by
  cases w with
  | lower j z =>
    cases j with
    | none => rfl
    | some i =>
      change material (L i) (G i (chart i z).1 (chart i z).2) ↔ material (L i) z
      rw [back]
  | upper i z =>
    change material (U i) (G i (chart i z).1 (chart i z).2) ↔ material (U i) z
    rw [back]
  | strip i a x d =>
    cases a
    · change (d ∈ Icc 0 h ∧ eMark (mate (mate i)) x) ↔ (eMark i x ∧ d ∈ Icc 0 h)
      rw [twice,and_comm]
    · change (fMark i x ∧ h-d ∈ Icc 0 h) ↔ (fMark i x ∧ d ∈ Icc 0 h)
      rw [turn]

theorem closed_iff (h : ℝ) (w : Slot) : w.label h ∈ sheet h ↔ w.closedAt h := by
  cases w with
  | lower j z =>
    cases j with
    | none => rfl
    | some i =>
      change panel (L i) (G i (chart i z).1 (chart i z).2) ↔ panel (L i) z
      rw [back]
  | upper i z =>
    change panel (U i) (G i (chart i z).1 (chart i z).2) ↔ panel (U i) z
    rw [back]
  | strip i a x d =>
    cases a
    · change (d ∈ Icc 0 h ∧ eIncl (mate (mate i)) x) ↔ (eIncl i x ∧ d ∈ Icc 0 h)
      rw [twice,and_comm]
    · change (fIncl i x ∧ h-d ∈ Icc 0 h) ↔ (fIncl i x ∧ d ∈ Icc 0 h)
      rw [turn]

theorem at_origin (h : ℝ) (w : Slot) : place (origin h) (w.label h) = w.loc h := by
  cases w with
  | lower j z =>
    cases j
    · rfl
    · simp [label,loc,level,place,local3,origin,initial,Plane.atXY,Pt.X,Pt.Y,Pt.Z,back]
  | upper i z =>
    simp [label,loc,level,place,local3,origin,initial,Plane.atXY,Pt.X,Pt.Y,Pt.Z,back]
  | strip i a x d =>
    cases a <;>
      simp [label,loc,level,place,local3,origin,initial,Plane.atXY,Pt.X,Pt.Y,Pt.Z,swap]

end Slot
end Prism.Folded
