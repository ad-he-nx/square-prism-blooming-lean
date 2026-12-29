module

public import Prism.MaterialData

/-! A motion whose endpoints are specified only up to congruence can be
normalized at both ends. Once the root is fixed, the three root anchors
determine each point up to reflection in the root. Pairwise distances
force this choice to be the same throughout the configuration. -/
@[expose] public noncomputable section
namespace Prism.Material
open Set Panel

def mirror (z : Pt) : Pt := (z.X,z.Y,-z.Z)

theorem mirror_dist (x y : Pt) : dist2 (mirror x) (mirror y) = dist2 x y := by
  simp only [mirror,dist2,Pt.X,Pt.Y,Pt.Z]
  ring

theorem mirror_inj : Function.Injective mirror := by
  have inv : Function.LeftInverse mirror mirror := by
    intro z
    simp [mirror,Pt.X,Pt.Y,Pt.Z]
  exact inv.injective

variable {h : ℝ}

theorem Motion.mirror {f : ℝ → Label → Pt} (hf : Motion h f) :
    Motion h (fun t z => Material.mirror (f t z)) := by
  refine ⟨?_,fun t ht => (hf.pose t ht).apply mirror_inj mirror_dist⟩
  intro z hz
  have hc := hf.cont z hz
  exact hc.fst.prodMk (hc.snd.fst.prodMk hc.snd.snd.neg)

theorem Anchored.mirror {f : Label → Pt} (hf : Anchored h f) :
    Anchored h (fun z => Material.mirror (f z)) := by
  intro x y hxy
  change Material.mirror (f (.b x y)) = base x y
  rw [hf x y hxy]
  simp [Material.mirror,base,Pt.X,Pt.Y,Pt.Z]

private theorem three_points {a b d : ℝ} (hd : d ≠ 0) {P Q : Pt}
    (ho : dist2 P (base a b) = dist2 Q (base a b))
    (hx : dist2 P (base (a+d) b) = dist2 Q (base (a+d) b))
    (hy : dist2 P (base a (b+d)) = dist2 Q (base a (b+d))) :
    P.X = Q.X ∧ P.Y = Q.Y ∧ P.Z^2 = Q.Z^2 := by
  simp only [dist2,base,Pt.X,Pt.Y,Pt.Z,sub_zero] at ho hx hy ⊢
  have ex : P.1 = Q.1 := by
    apply mul_left_cancel₀ hd
    linear_combination ho/2 - hx/2
  have ey : P.2.1 = Q.2.1 := by
    apply mul_left_cancel₀ hd
    linear_combination ho/2 - hy/2
  rw [ex,ey] at ho
  exact ⟨ex,ey,add_left_cancel ho⟩

theorem Congruent.coords {f g : Label → Pt} (he : Congruent h f g)
    (hh : 0 < h) (hf : Anchored h f) (hg : Anchored h g) (z : Label) (hz : z ∈ sheet h) :
    (f z).X = (g z).X ∧ (f z).Y = (g z).Y ∧ (f z).Z^2 = (g z).Z^2 := by
  have eq (a b : ℝ) (hab : Plate.b.domain h a b) :
      dist2 (f z) (base a b) = dist2 (g z) (base a b) := by
    have e := he _ hz (.b a b) hab
    rw [hf a b hab,hg a b hab] at e
    exact e
  let T := anchor hh .b
  exact three_points T.nz (eq _ _ T.o_mem) (eq _ _ T.x_mem) (eq _ _ T.y_mem)

/-- The reflection ambiguity from the root is global. -/
theorem Congruent.either {f g : Label → Pt} (he : Congruent h f g)
    (hh : 0 < h) (hf : Anchored h f) (hg : Anchored h g) :
    EqOn f g (sheet h) ∨ EqOn (fun z => mirror (f z)) g (sheet h) := by
  by_cases same : ∀ z ∈ sheet h, (f z).Z = (g z).Z
  · left
    intro z hz
    obtain ⟨hx,hy,_⟩ := he.coords hh hf hg z hz
    exact Prod.ext hx (Prod.ext hy (same z hz))
  push Not at same
  obtain ⟨a,ha,ha'⟩ := same
  obtain ⟨ax,ay,az⟩ := he.coords hh hf hg a ha
  have an : (f a).Z = -(g a).Z := by
    have e : ((f a).Z-(g a).Z)*((f a).Z+(g a).Z) = 0 := by linear_combination az
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ha'))
  have hn : (g a).Z ≠ 0 := by
    intro h0
    exact ha' (by rw [an,h0,neg_zero])
  right
  intro b hb
  obtain ⟨bx,by',bz⟩ := he.coords hh hf hg b hb
  refine Prod.ext bx (Prod.ext by' ?_)
  change -(f b).Z = (g b).Z
  have eq := he a ha b hb
  unfold dist2 at eq
  rw [ax,ay,bx,by',an] at eq
  apply mul_left_cancel₀ hn
  linear_combination bz/2 - eq/2

theorem spread_plane (h : ℝ) (z : Label) : (place (spread h) z).Z = 0 := by
  cases z <;> simp [place,spread,finalPose,Plane.atXY,local3,base,Pt.X,Pt.Y,Pt.Z]

theorem Congruent.flat {f : Label → Pt} (he : Congruent h f (place (spread h)))
    (hh : 0 < h) (hf : Anchored h f) : EqOn f (place (spread h)) (sheet h) := by
  intro z hz
  obtain ⟨hx,hy,hz'⟩ := he.coords hh hf (place_anchored h _) z hz
  refine Prod.ext hx (Prod.ext hy ?_)
  change (f z).Z = (place (spread h) z).Z
  rw [spread_plane] at hz' ⊢
  nlinarith only [hz']

theorem normalized (hh : 0 < h) (m : MaterialBloom h) :
    ∃ f : ℝ → Label → Pt, Motion h f ∧ (∀ t ∈ interval, Anchored h (f t)) ∧
      EqOn (f 0) (place (origin h)) (sheet h) ∧ EqOn (f 1) (place (spread h)) (sheet h) := by
  obtain ⟨f,hf,h₀,h₁⟩ := m
  have a : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩
  let g := fun t => fixed hh (f t)
  have hg : Motion h g := hf.fixed hh
  have ha : ∀ t ∈ interval, Anchored h (g t) := fun t ht => (hf.pose t ht).anchored hh
  have e₀ : Congruent h (g 0) (place (origin h)) := h₀.fixed (hf.pose 0 a) hh
  have e₁ : Congruent h (g 1) (place (spread h)) := h₁.fixed (hf.pose 1 b) hh
  rcases e₀.either hh (ha 0 a) (place_anchored h _) with e|e
  · exact ⟨g,hg,ha,e,e₁.flat hh (ha 1 b)⟩
  · exact ⟨fun t z => mirror (g t z),hg.mirror,fun t ht => (ha t ht).mirror,e,
      (e₁.apply mirror_dist).flat hh (ha 1 b).mirror⟩

end Prism.Material
