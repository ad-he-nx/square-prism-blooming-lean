module

public import Prism.Axes

/-! Recovering the transverse-plane coordinates from arbitrary affine isometries.
No parameterization by angles is assumed. The four hinge equalities identify
the origins and longitudinal directions, and orthogonality leaves just two
coordinates for each transverse unit vector. -/

@[expose] public noncomputable section
namespace Prism

theorem initial_rigid (h : ℝ) : (initial h).Rigid h := by
  simp [Branch.Rigid,initial,Plane.rigid,Plane.atXY,Pt.X,Pt.Y,Pt.Z,base]

theorem final_rigid (h : ℝ) : (finalPose h).Rigid h := by
  simp [Branch.Rigid,finalPose,Plane.rigid,Plane.atXY,Pt.X,Pt.Y,Pt.Z,base]

namespace Branch

private theorem perp {c s x y z : ℝ} (h : c^2+s^2=1)
    (hu : x^2+y^2+z^2=1) (ho : c*x+s*z=0) :
    y^2+(s*x-c*z)^2=1 ∧ x=s*(s*x-c*z) ∧ z= -c*(s*x-c*z) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (x^2+z^2)*h + hu - (c*x+s*z)*ho
  · linear_combination -x*h + c*ho
  · linear_combination -z*h + s*ho

private structure Frame (b : Branch) (h : ℝ) : Prop where
  eo : b.e.o = base 0 0
  ev : b.e.v = (0,1,0)
  ey : b.e.u.Y = 0
  uo : b.u.o = (h*b.e.u.X,0,h*b.e.u.Z)
  uv : b.u.v = (0,1,0)
  uy : b.u.u.Y = 0
  fu : b.f.u = b.u.u
  lu : b.l.u = b.u.u
  lo' : b.l.o = (h*b.e.u.X+h*b.f.v.X,h*b.f.v.Y,h*b.e.u.Z+h*b.f.v.Z)

private theorem extract {b : Branch} {h : ℝ} (hb : b.Rigid h) : Frame b h := by
  obtain ⟨re,ru,_,_,e,u,f,l⟩ := hb
  have eo : b.e.o = base 0 0 := by rw [← Plane.origin,e]
  have ev : b.e.v = (0,1,0) := by
    rw [← Plane.deltaY b.e 0, e, e]
    change ((0:ℝ)-0,(1:ℝ)-0,(0:ℝ)-0) = _
    norm_num
  have ey : b.e.u.Y = 0 := by
    have a := re.2.2
    simpa [ev,Pt.X,Pt.Y,Pt.Z] using a
  have uo : b.u.o = (h*b.e.u.X,0,h*b.e.u.Z) := by
    rw [← Plane.origin,← u]
    simp only [Plane.atXY,eo,ey]
    simp [base,Pt.X,Pt.Y,Pt.Z]
  have uv : b.u.v = (0,1,0) := by
    rw [← Plane.deltaY b.u 0, ← u, ← u, Plane.deltaY, ev]
  have uy : b.u.u.Y = 0 := by
    have a := ru.2.2
    simpa [uv,Pt.X,Pt.Y,Pt.Z] using a
  have fu : b.f.u = b.u.u := by
    rw [← Plane.deltaX b.f 0, ← f, ← f, Plane.deltaX]
  have lu : b.l.u = b.u.u := by
    rw [← Plane.deltaX b.l 0, ← l, ← l, Plane.deltaX, fu]
  have fo : b.f.o = b.u.o := by rw [← Plane.origin b.f, ← f, Plane.origin]
  refine ⟨eo,ev,ey,uo,uv,uy,fu,lu,?_⟩
  rw [← Plane.origin b.l,← l]
  simp [Plane.atXY,fo,uo,Pt.X,Pt.Y,Pt.Z]

private theorem transverse {b : Branch} {h : ℝ} (hb : b.Rigid h) :
    (b.A.1^2+b.A.2^2=1 ∧ b.B.1^2+b.B.2^2=1 ∧
     b.J.1^2+b.J.2^2=1 ∧ b.K.1^2+b.K.2^2=1) ∧
    b.f.v.X = b.u.u.Z*b.J.2 ∧ b.f.v.Z = -b.u.u.X*b.J.2 ∧
    b.l.v.X = b.u.u.Z*b.K.2 ∧ b.l.v.Z = -b.u.u.X*b.K.2 := by
  have d := extract hb
  obtain ⟨re,ru,rf,rl,_⟩ := hb
  have a : b.e.u.X^2+b.e.u.Z^2=1 := by simpa [d.ey] using re.1
  have z : b.u.u.X^2+b.u.u.Z^2=1 := by simpa [d.uy] using ru.1
  have f : b.u.u.X*b.f.v.X + b.u.u.Z*b.f.v.Z = 0 := by
    simpa [d.fu,d.uy] using rf.2.2
  have l : b.u.u.X*b.l.v.X + b.u.u.Z*b.l.v.Z = 0 := by
    simpa [d.lu,d.uy] using rl.2.2
  obtain ⟨cf,fx,fz⟩ := perp z rf.2.1 f
  obtain ⟨cl,lx,lz⟩ := perp z rl.2.1 l
  exact ⟨⟨a,z,cf,cl⟩,fx,fz,lx,lz⟩

theorem units {b : Branch} {h : ℝ} (hb : b.Rigid h) :
    b.A.1^2+b.A.2^2=1 ∧ b.B.1^2+b.B.2^2=1 ∧
    b.J.1^2+b.J.2^2=1 ∧ b.K.1^2+b.K.2^2=1 := (transverse hb).1

theorem form {b : Branch} {h : ℝ} (hb : b.Rigid h) :
    let p := raw h b.A b.B
    let q := raw h b.J b.K
    (∀ x y, b.u.atXY x y = up p x y) ∧ (∀ x y, b.l.atXY x y = lo p q x y) ∧
    (∀ t y, b.e.atXY (t*h) y = seg (base 0 y) (up p 0 y) t) ∧
    (∀ x t, b.f.atXY x (t*h) = seg (up p x 0) (lo p q x 0) t) := by
  have d := extract hb
  obtain ⟨_,fx,fz,lx,lz⟩ := transverse hb
  let p := raw h b.A b.B
  let q := raw h b.J b.K
  have hu : ∀ x y, b.u.atXY x y = up p x y := by
    intro x y
    have uy := d.uy
    simp only [Plane.atXY,d.uo,d.uv,up,Step.c,Step.x,Step.s,Step.z,p,raw,A,B,Pt.X,Pt.Y,Pt.Z,
      Prod.mk.injEq] at uy ⊢
    rw [uy]
    exact ⟨by ring,by ring,by ring⟩
  have hl : ∀ x y, b.l.atXY x y = lo p q x y := by
    intro x y
    simp only [Plane.atXY,d.lo',d.lu,d.uy,lo,Step.c,Step.x,Step.s,Step.z,p,q,raw,A,B,
      Prod.mk.injEq]
    simp only [Pt.X,Pt.Y,Pt.Z] at fx fz lx lz ⊢
    rw [fx,fz,lx,lz]
    change _ ∧ (_ = b.l.v.2.1*y + h*b.f.v.2.1) ∧ _
    exact ⟨by ring,by ring,by ring⟩
  obtain ⟨_,_,_,_,e,u,f,l⟩ := hb
  refine ⟨hu,hl,?_,?_⟩
  · intro t y
    rw [Plane.segX,e,u,hu]
  · intro x t
    rw [Plane.segY,← f,l,hu,hl]

theorem dirs {b : ℝ → Branch} {I : Set ℝ} (hb : Branch.Moves b I) :
    ContinuousOn (fun t => (b t).A) I ∧ ContinuousOn (fun t => (b t).B) I ∧
    ContinuousOn (fun t => (b t).J) I ∧ ContinuousOn (fun t => (b t).K) I := by
  obtain ⟨⟨_,eu,_⟩,⟨_,uu,_⟩,⟨_,_,fv⟩,⟨_,_,lv⟩⟩ := hb
  unfold A B J K Pt.X Pt.Y Pt.Z
  exact ⟨eu.fst.prodMk eu.snd.snd,uu.fst.prodMk uu.snd.snd,
    fv.snd.fst.prodMk ((uu.snd.snd.mul fv.fst).sub (uu.fst.mul fv.snd.snd)),
    lv.snd.fst.prodMk ((uu.snd.snd.mul lv.fst).sub (uu.fst.mul lv.snd.snd))⟩

end Branch
end Prism
