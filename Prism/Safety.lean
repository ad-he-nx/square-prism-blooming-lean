module

public import Prism.Scene
public import Prism.Pose

@[expose] public noncomputable section
namespace Prism
open Set Poly Placed

theorem toSafe {D : Tiles} {h : ℝ} {s : Scene} {u l : Side → Step}
    (w : Placed h s u l) (hh : 0 < h) (hs : Unobstructed D h s) (i : Side) (a : Bool) :
    Safe D i a (u i) (l i) (u (mate i)) (u (other i a)) := by
  constructor
  · intro x y X Y hu hm he
    apply hs.sep (.u i x y) (.u (mate i) Y X) hu (inMate hm)
      (by simp [noMate i])
    rw [w.upper,w.partner,he]
  · intro x y X Y hu hm he
    apply hs.sep (.u i x y) (.u (other i a) _ _) hu (inFar hm)
      (by simp [noOther i a])
    rw [w.upper,w.remote,he]
  · intro x y X Y hl hb he
    apply hs.sep (.l i x y) (.b (G i X Y).1 (G i X Y).2) hl hb (by simp)
    rw [w.lower,bottom,he]
  · intro x y X Y hl hm he
    apply hs.sep (.l i x y) (.u (other i a) _ _) hl (inFar hm) (by simp)
    rw [w.lower,w.remote,he]
  · intro x y X Y hl hm he
    apply hs.sep (.l i x y) (.u (mate i) Y X) hl (inMate hm) (by simp)
    rw [w.lower,w.partner,he]
  · intro x y X Y hb hm he
    apply hs.sep (.b (G i x y).1 (G i x y).2) (.u (mate i) Y X) hb (inMate hm) (by simp)
    rw [bottom,w.partner,he]
  · intro t X Y ht hm he
    apply hs.sep (.f i _ _) (.u (mate i) Y X) (inF i hh ht) (inMate hm) (by simp)
    rw [w.stripF,w.partner,he]
  · intro t X Y ht hl he
    apply hs.sep (.e (mate i) _ _) (.l i X Y) (inE i hh ht) hl (by simp)
    rw [w.stripE,w.lower,he]

def preU (h : ℝ) (s : Scene) (i : Side) := raw h (s i).A (s i).B
def preL (h : ℝ) (s : Scene) (i : Side) := raw h (s i).J (s i).K

theorem prePlaced {h : ℝ} {s : Scene} (hs : rigid h s) :
    Placed h s (preU h s) (preL h s) :=
  ⟨fun i => (Branch.form (hs i)).1,fun i => (Branch.form (hs i)).2.1,fun i => (Branch.form (hs i)).2.2.1,
    fun i => (Branch.form (hs i)).2.2.2⟩

abbrev width : ℝ := 1/1000000000000

def FreeDir (h : ℝ) (A B : Dir) : Prop :=
  DirectionOK A B ∧ (recover A B).Clear h width

theorem freeDir {h : ℝ} {A B : Dir} (ha : A.1^2+A.2^2=1) (hb : B.1^2+B.2^2=1)
    (cross : ∀ x y, x ∈ Ioo (0:ℝ) width → y ∈ Ioo (0:ℝ) width →
      ¬ (x = h*A.1+B.1*y ∧ 0 = h*A.2+B.2*y))
    (base : A = (1,0) → False) (tip : B = (-A.1,-A.2) → False) :
    FreeDir h A B := by
  have hd : DirectionOK A B := ⟨ha,hb,base,tip⟩
  refine ⟨hd,?_⟩
  intro x y hx hy
  rw [(recover_fst hd).1,(recover_fst hd).2,recover_rotate hd]
  exact cross x y hx hy

end Prism
