module

public import Prism.Isometry
public import Prism.Axes

/-! Fixing a moving root by a continuous change of Euclidean frame.
The normal is given by the ordered cross product, so no choice of its
sign along the motion is necessary. -/
@[expose] public noncomputable section
namespace Prism.Frame
open Set Panel

def dot (u v : Pt) : ℝ := u.X*v.X + u.Y*v.Y + u.Z*v.Z
def cross (u v : Pt) : Pt :=
  (u.Y*v.Z-u.Z*v.Y, u.Z*v.X-u.X*v.Z, u.X*v.Y-u.Y*v.X)

def view (p : Plane) (x : Pt) : Pt :=
  (dot (x-p.o) p.u,dot (x-p.o) p.v,dot (x-p.o) (cross p.u p.v))

private theorem gram (u v z : Pt) :
    (dot u u * dot v v - dot u v ^ 2) * dot z z =
      dot v v * dot z u ^ 2 + dot u u * dot z v ^ 2 -
      2 * dot u v * dot z u * dot z v + dot z (cross u v) ^ 2 := by
  simp only [dot,cross,Pt.X,Pt.Y,Pt.Z]
  ring

private theorem unit {p : Plane} (hp : p.rigid) :
    dot p.u p.u = 1 ∧ dot p.v p.v = 1 ∧ dot p.u p.v = 0 := by
  simpa only [dot,Plane.rigid,pow_two] using hp

private theorem norm_eq {p : Plane} (hp : p.rigid) (z : Pt) :
    dot z z = dot z p.u ^ 2 + dot z p.v ^ 2 + dot z (cross p.u p.v) ^ 2 := by
  obtain ⟨hu,hv,huv⟩ := unit hp
  simpa [hu,hv,huv] using gram p.u p.v z

private theorem diff (x y b w : Pt) : dot (x-b) w - dot (y-b) w = dot (x-y) w := by
  simp only [dot,Pt.X,Pt.Y,Pt.Z,Prod.fst_sub,Prod.snd_sub]
  ring

theorem dist {p : Plane} (hp : p.rigid) (x y : Pt) :
    dist2 (view p x) (view p y) = dist2 x y := by
  change (dot (x-p.o) p.u - dot (y-p.o) p.u)^2 +
    (dot (x-p.o) p.v - dot (y-p.o) p.v)^2 +
    (dot (x-p.o) (cross p.u p.v) - dot (y-p.o) (cross p.u p.v))^2 = _
  rw [diff,diff,diff,← norm_eq hp]
  simp only [dot,dist2,pow_two,Pt.X,Pt.Y,Pt.Z,Prod.fst_sub,Prod.snd_sub]

theorem inj {p : Plane} (hp : p.rigid) : Function.Injective (view p) := by
  intro x y he
  have hh := dist hp x y
  rw [he] at hh
  simp only [dist2,Pt.X,Pt.Y,Pt.Z,sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero] at hh
  have hx := sq_nonneg (x.1 - y.1)
  have hy := sq_nonneg (x.2.1 - y.2.1)
  have hz := sq_nonneg (x.2.2 - y.2.2)
  exact Prod.ext (by nlinarith only [hh,hx,hy,hz])
    (Prod.ext (by nlinarith only [hh,hx,hy,hz]) (by nlinarith only [hh,hx,hy,hz]))

theorem root {p : Plane} (hp : p.rigid) (x y : ℝ) :
    view p (p.atXY x y) = base x y := by
  obtain ⟨hu,hv,huv⟩ := unit hp
  simp only [view,cross,base,dot,Plane.atXY,Pt.X,Pt.Y,Pt.Z,Prod.fst_sub,
    Prod.snd_sub,Prod.mk.injEq] at hu hv huv ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination x*hu + y*huv
  · linear_combination x*huv + y*hv
  · ring

theorem canonical (x : Pt) : view rootPlane x = x := by
  simp [view,rootPlane,dot,cross,Pt.X,Pt.Y,Pt.Z]

theorem moves {I : Set ℝ} {p : ℝ → Plane} {x : ℝ → Pt}
    (hp : Plane.Moves p I) (hx : ContinuousOn x I) :
    ContinuousOn (fun t => view (p t) (x t)) I := by
  obtain ⟨ho,hu,hv⟩ := hp
  unfold view dot cross Pt.X Pt.Y Pt.Z
  fun_prop

end Prism.Frame
