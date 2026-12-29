module

public import Prism.Sheet

/-! Transform the global non-overlap condition into the local tests. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

structure Placed (h : ℝ) (s : Scene) (u l : Side → Step) : Prop where
  U : ∀ i x y, (s i).u.atXY x y = up (u i) x y
  L : ∀ i x y, (s i).l.atXY x y = lo (u i) (l i) x y
  E : ∀ i t y, (s i).e.atXY (t*h) y = seg (base 0 y) (up (u i) 0 y) t
  F : ∀ i x t, (s i).f.atXY x (t*h) = seg (up (u i) x 0) (lo (u i) (l i) x 0) t

theorem Unobstructed.sep {D : Tiles} {h : ℝ} {s : Scene} (hs : Unobstructed D h s)
    (k k' : Label) (hk : k ∈ inside D h) (hk' : k' ∈ inside D h) (hn : k ≠ k') :
    place s k ≠ place s k' := fun he => hn (hs hk hk' he)

theorem swapG (i : Side) (x y : ℝ) : G (mate i) y x = G i x y := by
  rcases i with ⟨b,c⟩; cases b <;> cases c <;> rfl

theorem mateMate (i : Side) : mate (mate i) = i := by
  rcases i with ⟨b,c⟩; cases c <;> rfl

theorem noMate (i : Side) : i ≠ mate i := by
  rcases i with ⟨b,c⟩; cases c <;> simp [mate]

theorem noOther (i : Side) (a : Bool) : i ≠ other i a := by
  rcases i with ⟨b,c⟩; cases b <;> cases a <;> simp [other,adj,opp]

def farX (a : Bool) (x y : ℝ) := if a then 1-y else 1-x
def farY (a : Bool) (x y : ℝ) := if a then 1-x else 1-y

theorem farG (i : Side) (a : Bool) (x y : ℝ) :
    G (other i a) (farX a x y) (farY a x y) = G i x y := by
  rcases i with ⟨b,c⟩
  cases b <;> cases c <;> cases a <;> simp [G,other,adj,opp,farX,farY]

theorem inMate {D : Tiles} {h x y : ℝ} {i : Side} (hu : uAt D i (mate i) x y) :
    Label.u (mate i) y x ∈ inside D h := by
  change D.U (mate i) (G (mate i) y x)
  rw [swapG]; exact hu

theorem inFar {D : Tiles} {h x y : ℝ} {i : Side} {a : Bool} (hu : uAt D i (other i a) x y) :
    Label.u (other i a) (farX a x y) (farY a x y) ∈ inside D h := by
  change D.U (other i a) (G (other i a) (farX a x y) (farY a x y))
  rw [farG]; exact hu

namespace Placed
variable {D : Tiles} {h : ℝ} {s : Scene} {u l : Side → Step}

theorem upper (w : Placed h s u l) (i : Side) (x y : ℝ) :
    place s (.u i x y) = local3 i (up (u i) x y) := by rw [place,w.U]

theorem lower (w : Placed h s u l) (i : Side) (x y : ℝ) :
    place s (.l i x y) = local3 i (lo (u i) (l i) x y) := by rw [place,w.L]

theorem bottom (s : Scene) (i : Side) (x y : ℝ) :
    place s (.b (G i x y).1 (G i x y).2) = local3 i (base x y) := rfl

theorem partner (w : Placed h s u l) (i : Side) (x y : ℝ) :
    place s (.u (mate i) y x) = local3 i (sideUp (u (mate i)) x y) := by
  rw [w.upper]
  simp only [local3,Pt.X,Pt.Y,Pt.Z,up,sideUp,swapG]

theorem remote (w : Placed h s u l) (i : Side) (a : Bool) (x y : ℝ) :
    place s (.u (other i a) (farX a x y) (farY a x y)) =
      local3 i (farUp a (u (other i a)) x y) := by
  rw [w.upper]
  rcases i with ⟨b,c⟩
  cases b <;> cases c <;> cases a <;>
    simp [other,adj,opp,G,local3,Pt.X,Pt.Y,Pt.Z,farX,farY,up,farUp]

theorem stripE (w : Placed h s u l) (i : Side) (x t : ℝ) :
    place s (.e (mate i) (t*h) x) =
    local3 i (seg (base x 0) (sideUp (u (mate i)) x 0) t) := by
  rw [place,w.E]
  simp only [local3,Pt.X,Pt.Y,Pt.Z,seg,base,up,sideUp,swapG]

theorem stripF (w : Placed h s u l) (i : Side) (x t : ℝ) :
    place s (.f i x (t*h)) =
    local3 i (seg (up (u i) x 0) (lo (u i) (l i) x 0) t) := by rw [place,w.F]

theorem inE {t : ℝ} (i : Side) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) 1) :
    Label.e (mate i) (t*h) (Prism.E i) ∈ inside D h := by
  change t*h ∈ Icc 0 h ∧ eMark (mate (mate i)) (Prism.E i)
  rw [mateMate]
  exact ⟨⟨mul_nonneg ht.1 hh.le, mul_le_of_le_one_left hh.le ht.2⟩,(marks_internal i).1⟩

theorem inF {t : ℝ} (i : Side) (hh : 0 < h) (ht : t ∈ Icc (0:ℝ) 1) :
    Label.f i Prism.F (t*h) ∈ inside D h :=
  ⟨(marks_internal i).2,mul_nonneg ht.1 hh.le, mul_le_of_le_one_left hh.le ht.2⟩

end Placed
end Prism
