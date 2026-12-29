module

public import Mathlib.Tactic.DeriveFintype
public import Prism.CutArc
public import Prism.Bridge
public import Prism.CapDisk
public import Prism.UpperPlane

/-! A counterexample to universal blooming of prescribed general unfoldings.
The family theorem keeps the witness explicit. The last theorem writes out
the negation of the public problem, including its quantifier order. -/
@[expose] public noncomputable section

namespace Prism
open Poly Oma OMA.S_wp_connellys_blooming_conjecture

deriving instance Fintype for Material.Plate
deriving instance Fintype for Oma.Gate

theorem counts : Fintype.card Material.Plate = 17 ∧ Fintype.card Oma.Gate = 16 ∧
    Polyline.route.length = 173 := by decide +kernel

theorem square_counterexample :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      VerifiedDrawing h ∧ ¬ MaterialBloom h ∧
      ∃ fold : Paper → Space, Chart h fold ∧ IsNet (body h) (domain h) fold flat ∧
        ¬ HasBlooming (body h) (domain h) fold flat := by
  obtain ⟨H,hH,hproof⟩ := Oma.transfer (upper_disk realizedDiskJoin)
    (lower_disk realizedDiskJoin) (upper_tri realizedDiskJoin) (lower_tri realizedDiskJoin)
  refine ⟨H,hH,fun h h0 h1 => ?_⟩
  obtain ⟨v,m,e,_⟩ := hproof h h0 h1
  exact ⟨v,m,e⟩

/-- An arbitrary affine plane in three-dimensional Euclidean space.
There is no target development or prescribed orientation in this definition. -/
def PlanarOn (D : Set Paper) (m : Paper → Space) : Prop :=
  ∃ n : Pt, n ≠ 0 ∧ ∃ c : ℝ, ∀ x ∈ D, Frame.dot n (p3.symm (m x)) = c

theorem flat_planar (D : Set Paper) : PlanarOn D flat := by
  refine ⟨(0,0,1), by simp, 0, fun x _ => ?_⟩
  rw [flat,p3.symm_apply_apply]
  simp [Frame.dot,Pt.X,Pt.Y,Pt.Z]

/-- Pull an arbitrary public motion ending in a plane back to the material
labels. Only the initial state enters the quantitative obstruction. -/
theorem forbid_plane {h : ℝ} (hh : 0 < h) {fold : Paper → Space}
    (hf : Chart h fold)
    (hu : ∀ f : ℝ → Label → Pt, Material.Motion h f →
      Material.Congruent h (f 0) (place (origin h)) →
      ∃ j : Bool, ¬ Material.Coplanar h (f 1) (false,j))
    {m : Paper → Space} (hm : PlanarOn (domain h) m) :
    ¬ HasBlooming (body h) (domain h) fold m := by
  intro hpath
  obtain ⟨g,hg,h₀,h₁⟩ := pull_motion hh hf hpath
  obtain ⟨j,hj⟩ := hu g hg h₀
  obtain ⟨n,hn,c,hnc⟩ := hm
  have hp (a : Label) (ha : a ∈ sheet h) : Frame.dot n (g 1 a) = c := by
    rw [h₁ ha,pull]
    exact hnc _ ⟨a,ha,rfl⟩
  exact hj ⟨n,hn,c,fun _ _ hz => hp _ hz,fun _ _ hz => hp _ hz⟩

/-- Theorem 1 of the paper. All conclusions hold with a common height
threshold. The motion in the last clause has no prescribed final state.
The pair at a given corner is indexed by the second Boolean. -/
theorem full_statement :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      VerifiedDrawing h ∧ ¬ MaterialBloom h ∧
      (∃ fold : Paper → Space, Chart h fold ∧
        fold '' interior (domain h) = frontier (body h) \ p3 '' cutTrace h ∧
        Function.Injective flat ∧ IsNet (body h) (domain h) fold flat ∧
        ¬ HasBlooming (body h) (domain h) fold flat ∧
        ∀ m : Paper → Space, PlanarOn (domain h) m →
          ¬ HasBlooming (body h) (domain h) fold m) ∧
      (∃ γ : ℝ → Pt, Continuous γ ∧ Set.InjOn γ (Set.Icc 0 1) ∧
        γ '' Set.Icc 0 1 = cutTrace h ∧ γ 0 = (0,0,h) ∧ γ 1 = (1,1,h)) ∧
      Solid.vertices h ⊆ cutTrace h ∧
      ∀ f : ℝ → Label → Pt, Material.Motion h f →
        Material.Congruent h (f 0) (place (origin h)) →
      ∃ g : ℝ → Label → Pt, Material.Motion h g ∧
        (∀ t ∈ interval, Material.Anchored h (g t)) ∧
        Set.EqOn (g 0) (place (origin h)) (sheet h) ∧
        (∀ t ∈ interval, Material.Congruent h (f t) (g t)) ∧
        ∀ t ∈ interval, ∀ b : Bool, ∃ j : Bool,
          ¬ Material.Coplanar h (f t) (b,j) ∧
          ∀ x y, (Material.Plate.u (b,j)).domain h x y →
            Panel.dist2 (g t (.u (b,j) x y)) (place (origin h) (.u (b,j) x y)) < (1.01*S)^2 := by
  obtain ⟨H,hH,ha⟩ := square_counterexample
  obtain ⟨J,hJ,hb⟩ := Material.confinement
  refine ⟨min H J,lt_min hH hJ,fun h h0 h1 => ?_⟩
  obtain ⟨hH',hJ'⟩ := lt_min_iff.mp h1
  obtain ⟨hd,hm,fold,hf,hn,hmf⟩ := ha h h0 hH'
  have hc := hb h h0 hJ'
  refine ⟨hd,hm,?_,cutTrace_arc h0,cutTrace_vertices h0,hc⟩
  have forbid : ∀ m : Paper → Space, PlanarOn (domain h) m →
      ¬ HasBlooming (body h) (domain h) fold m := by
    intro m hp
    apply forbid_plane h0 hf _ hp
    intro f hmo hfo
    obtain ⟨_,_,_,_,_,close⟩ := hc f hmo hfo
    obtain ⟨j,hj,_⟩ := close 1 ⟨zero_le_one,le_rfl⟩ false
    exact ⟨j,hj⟩
  exact ⟨fold,hf,hf.cut_surface h0,flat_injective,hn,hmf,forbid⟩

theorem not_every_net_blooms : ¬ EveryNetBlooms := by
  obtain ⟨H,hH,hp⟩ := square_counterexample
  obtain ⟨_,_,fold,_,hn,hm⟩ := hp (H/2) (half_pos hH) (half_lt_self hH)
  obtain ⟨V,_,he,hi⟩ := polyhedral_body (half_pos hH)
  intro h
  have hv := h V
  dsimp only at hv
  rw [he] at hv
  exact hm (hv hi _ _ _ hn)

end Prism

namespace OMA.S_wp_connellys_blooming_conjecture

theorem negative_answer :
    ¬ (∀ vertices : Finset Space, let P := convexHull ℝ (vertices : Set Space)
      (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
        IsNet P D folded flat → HasBlooming P D folded flat) :=
  Prism.not_every_net_blooms

end OMA.S_wp_connellys_blooming_conjecture
