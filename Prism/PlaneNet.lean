module

public import Prism.Zones
public import Prism.Attach
public import Prism.Pose

/-! No extra identifications, even of boundary points, in the planar layout. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

theorem spread_rigid (h : ℝ) : rigid h (spread h) := fun _ => final_rigid h
theorem origin_rigid (h : ℝ) : rigid h (origin h) := fun _ => initial_rigid h

namespace Flat

variable {h x y z w : ℝ} {a b : Label} {i j : Side}

theorem loc {z w : ℝ} (e : local3 i (x,y,0) = local3 i (z,w,0)) : x = z ∧ y = w := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp [local3,G,Pt.X,Pt.Y,Pt.Z] at e <;> tauto

theorem leafCoords (hc : i.1 = j.1)
    (e : local3 i (-h-x,-h-y,0) = local3 j (-h-z,-h-w,0)) : G i x y = G j z w := by
  obtain ⟨a,b⟩ := i; obtain ⟨c,d⟩ := j
  change a = c at hc; subst c
  cases a <;> cases b <;> cases d <;>
    simp [local3,G,Pt.X,Pt.Y,Pt.Z] at e ⊢ <;> tauto

def DisjointLeaves := ∀ i j : Side, ∀ z, panel (L i) z → panel (L j) z → i = j

theorem unique (hd : DisjointLeaves) (hh : 0 < h) (ha : a ∈ sheet h) (hb : b ∈ sheet h)
    (h1 : normal h a) (h2 : normal h b) (he : place (spread h) a = place (spread h) b) :
    a = b := by
  have hc : block a = block b := by
    rw [← readBlock (block a),← readBlock (block b),← lookup hh ha h1,← lookup hh hb h2,he]
  cases a <;> cases b <;> simp only [block,Block.top.injEq,Block.leaf.injEq,
    Block.inner.injEq,Block.outer.injEq,reduceCtorEq] at hc
  · simp [place,base] at he; simp [he]
  · rename_i i x y j z w
    subst j; rw [(positions i x y h).1,(positions i z w h).1] at he
    have := loc he; simp at this; simp [this]
  · rename_i i x y j z w
    rw [(positions i x y h).2.1,(positions j z w h).2.1] at he
    have hh' := leafCoords hc he
    have eq : i = j := by
      apply hd i j (G i x y) ha; rw [hh']; exact hb
    subst j; have := loc he; simp at this; simp [this]
  · rename_i i x y j z w
    subst j; rw [(positions i x y h).2.2.1,(positions i z w h).2.2.1] at he
    have := loc he; simp at this; simp [this]
  · rename_i i x y j z w
    subst j; rw [(positions i x y h).2.2.2,(positions i z w h).2.2.2] at he
    have := loc he; simp at this; simp [this]

theorem exactLayout (hd : DisjointLeaves) (hh : 0 < h) (ha : a ∈ sheet h) (hb : b ∈ sheet h) :
    place (spread h) a = place (spread h) b ↔ Glued h a b := by
  constructor
  · intro he
    obtain ⟨a',ha',h1,ga⟩ := normalize ha
    obtain ⟨b',hb',h2,gb⟩ := normalize hb
    rw [ga.eval (spread_rigid h),gb.eval (spread_rigid h)] at he
    have h' := unique hd hh ha' hb' h1 h2 he
    subst b'
    exact ga.trans gb.symm
  exact fun g => g.eval (spread_rigid h)

theorem planar (h : ℝ) (a : Label) : (place (spread h) a).Z = 0 := by
  cases a <;> simp [place,spread,finalPose,Plane.atXY,Pt.X,Pt.Y,Pt.Z,base,local3]

end Flat
end Prism
