module

public import Prism.Placement

/-! Equivalence of the affine plate model with distance-preserving placements
on the material itself. Three points in a right isosceles triangle determine
the placement. The material can be nonconvex and need not contain its
coordinate origin. -/

@[expose] public noncomputable section
namespace Prism.Panel
open Set

def dist2 (P Q : Pt) : ℝ := (P.X-Q.X)^2+(P.Y-Q.Y)^2+(P.Z-Q.Z)^2

def Preserves (D : ℝ → ℝ → Prop) (f : ℝ → ℝ → Pt) : Prop :=
  ∀ x y X Y, D x y → D X Y → dist2 (f x y) (f X Y) = (x-X)^2+(y-Y)^2

/-- A nonzero right isosceles material triangle. -/
structure Triangle (D : ℝ → ℝ → Prop) where
  a : ℝ
  b : ℝ
  d : ℝ
  nz : d ≠ 0
  o_mem : D a b
  x_mem : D (a+d) b
  y_mem : D a (b+d)

def slope (d : ℝ) (P Q : Pt) : Pt :=
  ((P.X-Q.X)/d,(P.Y-Q.Y)/d,(P.Z-Q.Z)/d)

def shift (a b : ℝ) (O U V : Pt) : Pt :=
  (O.X-a*U.X-b*V.X,O.Y-a*U.Y-b*V.Y,O.Z-a*U.Z-b*V.Z)

def fit (a b d : ℝ) (O U V : Pt) : Plane :=
  ⟨shift a b O (slope d U O) (slope d V O),slope d U O,slope d V O⟩

variable {D : ℝ → ℝ → Prop}

def lift (T : Triangle D) (f : ℝ → ℝ → Pt) : Plane :=
  fit T.a T.b T.d (f T.a T.b) (f (T.a+T.d) T.b) (f T.a (T.b+T.d))

theorem dist_formula {P : Plane} (h : P.rigid) (x y X Y : ℝ) :
    dist2 (P.atXY x y) (P.atXY X Y) = (x-X)^2+(y-Y)^2 := by
  obtain ⟨u,v,w⟩ := h
  simp only [dist2,Plane.atXY,Pt.X,Pt.Y,Pt.Z] at u v w ⊢
  linear_combination (x-X)^2 * u + (y-Y)^2 * v + 2*(x-X)*(y-Y)*w

theorem preserves {P : Plane} (h : P.rigid) (D : ℝ → ℝ → Prop) : Preserves D P.atXY :=
  fun x y X Y _ _ => dist_formula h x y X Y

private theorem triangle_dist {f : ℝ → ℝ → Pt} (T : Triangle D) (h : Preserves D f) :
    dist2 (f (T.a+T.d) T.b) (f T.a T.b) = T.d^2 ∧
    dist2 (f T.a (T.b+T.d)) (f T.a T.b) = T.d^2 ∧
    dist2 (f (T.a+T.d) T.b) (f T.a (T.b+T.d)) = 2*T.d^2 := by
  rw [h _ _ _ _ T.x_mem T.o_mem,h _ _ _ _ T.y_mem T.o_mem,h _ _ _ _ T.x_mem T.y_mem]
  exact ⟨by ring,by ring,by ring⟩

private theorem fit_rigid {a b d : ℝ} {O U V : Pt} (hd : d ≠ 0)
    (hu : dist2 U O = d^2) (hv : dist2 V O = d^2) (hw : dist2 U V = 2*d^2) :
    (fit a b d O U V).rigid := by
  simp only [Plane.rigid,fit,slope,dist2,Pt.X,Pt.Y,Pt.Z] at hu hv hw ⊢
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination hu
  · field_simp
    linear_combination hv
  · field_simp
    linear_combination hu/2 + hv/2 - hw/2

theorem rigid {f : ℝ → ℝ → Pt} (T : Triangle D) (h : Preserves D f) :
    (lift T f).rigid := by
  obtain ⟨hu,hv,hw⟩ := triangle_dist T h
  exact fit_rigid T.nz hu hv hw

/-- The weighted sum of the three squared distance identities gives
a squared norm which vanishes. -/
private theorem determined {d : ℝ} (O U V P : Pt) (X Y : ℝ)
    (hu : dist2 U O = d^2) (hv : dist2 V O = d^2) (hw : dist2 U V = 2*d^2)
    (hp : dist2 P O = X^2+Y^2) (hx : dist2 P U = (X-d)^2+Y^2)
    (hy : dist2 P V = X^2+(Y-d)^2) :
    d*(P.X-O.X)-X*(U.X-O.X)-Y*(V.X-O.X)=0 ∧
    d*(P.Y-O.Y)-X*(U.Y-O.Y)-Y*(V.Y-O.Y)=0 ∧
    d*(P.Z-O.Z)-X*(U.Z-O.Z)-Y*(V.Z-O.Z)=0 := by
  have hh : (d*(P.X-O.X)-X*(U.X-O.X)-Y*(V.X-O.X))^2 +
      (d*(P.Y-O.Y)-X*(U.Y-O.Y)-Y*(V.Y-O.Y))^2 +
      (d*(P.Z-O.Z)-X*(U.Z-O.Z)-Y*(V.Z-O.Z))^2 = 0 := by
    unfold dist2 at hu hv hw hp hx hy
    linear_combination d*(d-X-Y)*hp + d*X*hx + d*Y*hy -
      X*(d-X-Y)*hu - Y*(d-X-Y)*hv - X*Y*hw
  exact (show ∀ x y z : ℝ, x^2+y^2+z^2=0 → x=0 ∧ y=0 ∧ z=0 from by
    intro x y z e
    have a := sq_nonneg x
    have b := sq_nonneg y
    have c := sq_nonneg z
    exact ⟨by nlinarith only [e,a,b,c], by nlinarith only [e,a,b,c],
      by nlinarith only [e,a,b,c]⟩) _ _ _ hh

private theorem fit_at {a b d x y : ℝ} (hd : d ≠ 0) {O U V P : Pt}
    (hu : dist2 U O = d^2) (hv : dist2 V O = d^2) (hw : dist2 U V = 2*d^2)
    (hp : dist2 P O = (x-a)^2+(y-b)^2) (hx : dist2 P U = (x-(a+d))^2+(y-b)^2)
    (hy : dist2 P V = (x-a)^2+(y-(b+d))^2) :
    (fit a b d O U V).atXY x y = P := by
  rw [← sub_sub] at hx hy
  obtain ⟨x₀,y₀,z₀⟩ := determined O U V P (x-a) (y-b) hu hv hw hp hx hy
  simp only [Plane.atXY,fit,slope,shift,Pt.X,Pt.Y,Pt.Z] at x₀ y₀ z₀ ⊢
  apply Prod.ext
  · dsimp only
    field_simp
    linear_combination -x₀
  apply Prod.ext
  · dsimp only
    field_simp
    linear_combination -y₀
  · dsimp only
    field_simp
    linear_combination -z₀

theorem agrees {f : ℝ → ℝ → Pt} (T : Triangle D) (h : Preserves D f)
    {x y : ℝ} (hxy : D x y) : (lift T f).atXY x y = f x y := by
  obtain ⟨hu,hv,hw⟩ := triangle_dist T h
  exact fit_at T.nz hu hv hw (h _ _ _ _ hxy T.o_mem)
    (h _ _ _ _ hxy T.x_mem) (h _ _ _ _ hxy T.y_mem)


/-- Affine extension is unique even among affine maps whose coefficients have
not yet been shown orthonormal. -/
theorem lift_plane (T : Triangle D) (P : Plane) : lift T P.atXY = P := by
  have hd := T.nz
  have hu : slope T.d (P.atXY (T.a+T.d) T.b) (P.atXY T.a T.b) = P.u := by
    apply Prod.ext
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
    apply Prod.ext
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
  have hv : slope T.d (P.atXY T.a (T.b+T.d)) (P.atXY T.a T.b) = P.v := by
    apply Prod.ext
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
    apply Prod.ext
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
    · simp only [slope,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
      field_simp
      ring
  have ho : shift T.a T.b (P.atXY T.a T.b) P.u P.v = P.o := by
    apply Prod.ext
    · simp only [shift,Plane.atXY,Pt.X,Pt.Y,Pt.Z]; ring
    apply Prod.ext
    · simp only [shift,Plane.atXY,Pt.X,Pt.Y,Pt.Z]; ring
    · simp only [shift,Plane.atXY,Pt.X,Pt.Y,Pt.Z]; ring
  unfold lift fit
  rw [hu,hv,ho]

theorem rigid_iff (T : Triangle D) (P : Plane) : P.rigid ↔ Preserves D P.atXY := by
  refine ⟨fun h => preserves h D,fun h => ?_⟩
  simpa only [lift_plane] using rigid T h

theorem unique {f : ℝ → ℝ → Pt} (T : Triangle D) {P : Plane}
    (h : ∀ x y, D x y → P.atXY x y = f x y) : P = lift T f := by
  calc
    P = lift T P.atXY := (lift_plane T P).symm
    _ = lift T f := by
      unfold lift
      rw [h _ _ T.o_mem,h _ _ T.x_mem,h _ _ T.y_mem]

theorem exists_unique {f : ℝ → ℝ → Pt} (T : Triangle D) (h : Preserves D f) :
    ∃! P : Plane, P.rigid ∧ ∀ x y, D x y → P.atXY x y = f x y :=
  ⟨lift T f,⟨rigid T h,fun _ _ hxy => agrees T h hxy⟩,fun _ hP => unique T hP.2⟩

/-- Only continuity of the trajectories of the three material anchors is needed. -/
theorem moves_of_three {I : Set ℝ} (T : Triangle D) {f : ℝ → ℝ → ℝ → Pt}
    (h₀ : ContinuousOn (fun t => f t T.a T.b) I)
    (h₁ : ContinuousOn (fun t => f t (T.a+T.d) T.b) I)
    (h₂ : ContinuousOn (fun t => f t T.a (T.b+T.d)) I) :
    Plane.Moves (fun t => lift T (f t)) I := by
  have c₁ : ContinuousOn (fun t => slope T.d (f t (T.a+T.d) T.b) (f t T.a T.b)) I := by
    unfold slope Pt.X Pt.Y Pt.Z
    exact ((h₁.fst.sub h₀.fst).div_const _).prodMk (((h₁.snd.fst.sub h₀.snd.fst).div_const _).prodMk
      ((h₁.snd.snd.sub h₀.snd.snd).div_const _))
  have c₂ : ContinuousOn (fun t => slope T.d (f t T.a (T.b+T.d)) (f t T.a T.b)) I := by
    unfold slope Pt.X Pt.Y Pt.Z
    exact ((h₂.fst.sub h₀.fst).div_const _).prodMk (((h₂.snd.fst.sub h₀.snd.fst).div_const _).prodMk
      ((h₂.snd.snd.sub h₀.snd.snd).div_const _))
  refine ⟨?_,c₁,c₂⟩
  exact ((h₀.fst.sub (continuousOn_const.mul c₁.fst)).sub (continuousOn_const.mul c₂.fst)).prodMk
    (((h₀.snd.fst.sub (continuousOn_const.mul c₁.snd.fst)).sub
        (continuousOn_const.mul c₂.snd.fst)).prodMk
      ((h₀.snd.snd.sub (continuousOn_const.mul c₁.snd.snd)).sub (continuousOn_const.mul c₂.snd.snd)))

theorem moves {I : Set ℝ} (T : Triangle D) {f : ℝ → ℝ → ℝ → Pt}
    (hc : ∀ x y, D x y → ContinuousOn (fun t => f t x y) I) :
    Plane.Moves (fun t => lift T (f t)) I :=
  moves_of_three T (hc _ _ T.o_mem) (hc _ _ T.x_mem) (hc _ _ T.y_mem)

theorem moves_iff {I : Set ℝ} (T : Triangle D) (P : ℝ → Plane) :
    Plane.Moves P I ↔ ∀ x y, D x y → ContinuousOn (fun t => (P t).atXY x y) I := by
  constructor
  · rintro ⟨ho,hu,hv⟩ x y _
    unfold Plane.atXY Pt.X Pt.Y Pt.Z
    fun_prop
  · intro hm
    simpa only [lift_plane] using moves T (f:=fun t => (P t).atXY) hm

end Prism.Panel
