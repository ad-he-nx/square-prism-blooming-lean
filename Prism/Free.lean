module

public import Prism.Safety
public import Prism.Clipping

/-! A rigid placement without interior coincidences has genuine, continuous
hinge coordinates. Superposed transverse rays are excluded at each hinge. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly Placed

variable {D : Tiles} {s : Scene} {h : ℝ}

theorem upperFree (hd : Patches D) (hh : 0 < h) (hl : h < width) (hw : rigid h s)
    (hs : Unobstructed D h s) (i : Side) : FreeDir h (s (mate i)).A (s (mate i)).B := by
  have w := prePlaced hw
  obtain ⟨ha,hb,_⟩ := Branch.units (hw (mate i))
  have hmid : h/2 ∈ Ioo (0:ℝ) width := ⟨half_pos hh, (half_lt_self hh).trans hl⟩
  have ht : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have he := inE (D := D) i hh ht
  have hbottom (x : ℝ) (hx : x ∈ Ioo (0:ℝ) width) :
      Label.b (G i (E i) x).1 (G i (E i) x).2 ∈ inside D h :=
    (hd.cylinder i x hx.1 hx.2.le).1
  have hmate (x : ℝ) (hx : x ∈ Ioo (0:ℝ) width) :
      Label.u (mate i) x (E i) ∈ inside D h :=
    inMate (hd.cylinder i x hx.1 hx.2.le).2.1
  apply freeDir ha hb
  · intro x y hx hy e
    apply hs.sep _ _ (hbottom x hx) (hmate y hy) (by simp)
    rw [bottom,w.partner]; apply congrArg (local3 i)
    simp only [base,sideUp,preU,raw,Step.c,Step.s,Step.x,Step.z,Prod.mk.injEq]
    exact ⟨trivial, e.1.trans (add_comm _ _), e.2.trans (add_comm _ _)⟩
  · intro eq
    apply hs.sep _ _ (hbottom _ hmid) he (by simp)
    rw [bottom,w.stripE]; apply congrArg (local3 i)
    simp only [base,sideUp,preU,raw,Step.c,Step.s,Step.x,Step.z,seg,Pt.X,Pt.Y,Pt.Z,eq,
      Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring
  · intro eq
    apply hs.sep _ _ (hmate _ hmid) he (by simp)
    rw [w.partner,w.stripE]; apply congrArg (local3 i)
    simp only [base,sideUp,preU,raw,Step.c,Step.s,Step.x,Step.z,seg,Pt.X,Pt.Y,Pt.Z,eq,
      Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring

theorem lowerFree (hd : Patches D) (hh : 0 < h) (hl : h < width) (hw : rigid h s)
    (hs : Unobstructed D h s) (i : Side) : FreeDir h (s i).J (s i).K := by
  have w := prePlaced hw
  obtain ⟨_,_,ha,hb⟩ := Branch.units (hw i)
  have hmid : h/2 ∈ Ioo (0:ℝ) width := ⟨half_pos hh, (half_lt_self hh).trans hl⟩
  have ht : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have he := inF (D := D) i hh ht
  have htop (x : ℝ) (hx : x ∈ Ioo (0:ℝ) width) : Label.u i F x ∈ inside D h :=
    (hd.cylinder i x hx.1 hx.2.le).2.2.1
  have hleaf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) width) : Label.l i F x ∈ inside D h :=
    (hd.cylinder i x hx.1 hx.2.le).2.2.2
  apply freeDir ha hb
  · intro x y hx hy e
    apply hs.sep _ _ (htop x hx) (hleaf y hy) (by simp)
    rw [w.upper,w.lower]; apply congrArg (local3 i)
    have ez := e.2.trans (add_comm _ _)
    simp only [up,lo,preL,raw,Step.c,Step.s,Step.x,Step.z,← ez,mul_zero,add_zero,sub_zero]
    rw [e.1,add_comm (h * (s i).J.1)]
  · intro eq
    apply hs.sep _ _ (htop _ hmid) he (by simp)
    rw [w.upper,w.stripF]; apply congrArg (local3 i)
    simp only [up,lo,preL,raw,Step.c,Step.s,Step.x,Step.z,seg,Pt.X,Pt.Y,Pt.Z,eq,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring
  · intro eq
    apply hs.sep _ _ (hleaf _ hmid) he (by simp)
    rw [w.lower,w.stripF]; apply congrArg (local3 i)
    simp only [up,lo,preL,raw,Step.c,Step.s,Step.x,Step.z,seg,Pt.X,Pt.Y,Pt.Z,eq,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring

end Prism
