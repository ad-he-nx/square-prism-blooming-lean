module

public import Prism.Placement

/-! A match at two distinct positions suffices for an entire affine hinge.
Each strip interpolates linearly between its two long edges. -/
@[expose] public noncomputable section
namespace Prism

def rootPlane : Plane := ⟨(0,0,0),(1,0,0),(0,1,0)⟩

theorem rootPlane_at (x y : ℝ) : rootPlane.atXY x y = base x y := by
  simp [rootPlane,Plane.atXY,Pt.X,Pt.Y,Pt.Z,base]

namespace Plane

theorem line_agree (p q : Plane) (x y X Y a b A B : ℝ) {r s : ℝ} (h : r ≠ s)
    (hr : p.atXY (x+r*a) (y+r*b) = q.atXY (X+r*A) (Y+r*B))
    (hs : p.atXY (x+s*a) (y+s*b) = q.atXY (X+s*A) (Y+s*B)) (t : ℝ) :
    p.atXY (x+t*a) (y+t*b) = q.atXY (X+t*A) (Y+t*B) := by
  simp only [atXY,Prod.mk.injEq] at hr hs ⊢
  obtain ⟨rx,ry,rz⟩ := hr
  obtain ⟨sx,sy,sz⟩ := hs
  refine ⟨?_,?_,?_⟩
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r-s)*_ = (0:ℝ) from ?_)).resolve_left (sub_ne_zero.mpr h)
    linear_combination (t-s)*rx + (r-t)*sx
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r-s)*_ = (0:ℝ) from ?_)).resolve_left (sub_ne_zero.mpr h)
    linear_combination (t-s)*ry + (r-t)*sy
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (r-s)*_ = (0:ℝ) from ?_)).resolve_left (sub_ne_zero.mpr h)
    linear_combination (t-s)*rz + (r-t)*sz

theorem axisY {p q : Plane} {x X r s : ℝ} (h : r ≠ s)
    (hr : p.atXY x r = q.atXY X r) (hs : p.atXY x s = q.atXY X s) (t : ℝ) :
    p.atXY x t = q.atXY X t := by
  simpa using line_agree p q x 0 X 0 0 1 0 1 h (by simpa using hr) (by simpa using hs) t

theorem axisX {p q : Plane} {y Y r s : ℝ} (h : r ≠ s)
    (hr : p.atXY r y = q.atXY r Y) (hs : p.atXY s y = q.atXY s Y) (t : ℝ) :
    p.atXY t y = q.atXY t Y := by
  simpa using line_agree p q 0 y 0 Y 1 0 1 0 h (by simpa using hr) (by simpa using hs) t

theorem deltaX (p : Plane) (y : ℝ) : p.atXY 1 y - p.atXY 0 y = p.u := by
  apply Prod.ext
  · change p.o.X + 1*p.u.X + y*p.v.X - (p.o.X + 0*p.u.X + y*p.v.X) = p.u.X
    ring
  apply Prod.ext
  · change p.o.Y + 1*p.u.Y + y*p.v.Y - (p.o.Y + 0*p.u.Y + y*p.v.Y) = p.u.Y
    ring
  · change p.o.Z + 1*p.u.Z + y*p.v.Z - (p.o.Z + 0*p.u.Z + y*p.v.Z) = p.u.Z
    ring

theorem deltaY (p : Plane) (x : ℝ) : p.atXY x 1 - p.atXY x 0 = p.v := by
  apply Prod.ext
  · change p.o.X + x*p.u.X + 1*p.v.X - (p.o.X + x*p.u.X + 0*p.v.X) = p.v.X
    ring
  apply Prod.ext
  · change p.o.Y + x*p.u.Y + 1*p.v.Y - (p.o.Y + x*p.u.Y + 0*p.v.Y) = p.v.Y
    ring
  · change p.o.Z + x*p.u.Z + 1*p.v.Z - (p.o.Z + x*p.u.Z + 0*p.v.Z) = p.v.Z
    ring

theorem origin (p : Plane) : p.atXY 0 0 = p.o := by
  simp [atXY,Pt.X,Pt.Y,Pt.Z]

theorem segX (p : Plane) (y t h : ℝ) :
    p.atXY (t*h) y = seg (p.atXY 0 y) (p.atXY h y) t := by
  simp only [atXY,seg,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem segY (p : Plane) (x t h : ℝ) :
    p.atXY x (t*h) = seg (p.atXY x 0) (p.atXY x h) t := by
  simp only [atXY,seg,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

end Plane

/-- Only the endpoint equations of the four hinges are needed to obtain a rigid branch. -/
theorem Branch.rigid_two {b : Branch} {h e₀ e₁ f₀ f₁ : ℝ} (he : e₀ ≠ e₁) (hf : f₀ ≠ f₁)
    (re : b.e.rigid) (ru : b.u.rigid) (rf : b.f.rigid) (rl : b.l.rigid)
    (hb₀ : b.e.atXY 0 e₀ = base 0 e₀) (hb₁ : b.e.atXY 0 e₁ = base 0 e₁)
    (hu₀ : b.e.atXY h e₀ = b.u.atXY 0 e₀) (hu₁ : b.e.atXY h e₁ = b.u.atXY 0 e₁)
    (hf₀ : b.u.atXY f₀ 0 = b.f.atXY f₀ 0) (hf₁ : b.u.atXY f₁ 0 = b.f.atXY f₁ 0)
    (hl₀ : b.f.atXY f₀ h = b.l.atXY f₀ 0) (hl₁ : b.f.atXY f₁ h = b.l.atXY f₁ 0) :
    b.Rigid h := by
  refine ⟨re,ru,rf,rl,?_,Plane.axisY he hu₀ hu₁,Plane.axisX hf hf₀ hf₁,Plane.axisX hf hl₀ hl₁⟩
  intro y
  rw [← rootPlane_at] at hb₀ hb₁ ⊢
  exact Plane.axisY he hb₀ hb₁ y

end Prism
