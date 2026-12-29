module

public import Prism.OmaPatch

/-! The public motion implies a motion of the material points. Rigidity
is stipulated on connected open patches in the original facets and then
extended to each whole closed plate by continuity. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture Material

variable {h : ℝ} {fold : Paper → Space}

private theorem extend_dist {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {D : Set X} {f g : X → Y}
    (hd : closure (interior D) = D) (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ x ∈ interior D, ∀ y ∈ interior D, dist (f x) (f y) = dist (g x) (g y)) :
    ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) = dist (g x) (g y) := by
  let d := fun (k : X → Y) (w : X × X) => dist (k w.1) (k w.2)
  have hc {k : X → Y} (hk : ContinuousOn k D) : ContinuousOn (d k) (D ×ˢ D) :=
    continuous_dist.comp_continuousOn (hk.prodMap hk)
  have eq : EqOn (d f) (d g) (interior D ×ˢ interior D) := fun _ hw => he _ hw.1 _ hw.2
  have heq : EqOn (d f) (d g) (D ×ˢ D) :=
    eq.of_subset_closure (hc hf) (hc hg) (prod_mono interior_subset interior_subset)
      (by rw [closure_prod_eq,hd])
  exact fun x hx y hy => heq (show (x,y) ∈ D ×ˢ D from ⟨hx,hy⟩)

theorem rigid_distance (hh : 0 < h) (hf : Chart h fold)
    {m : Paper → Space} (hm : ContinuousOn m (domain h))
    (hr : RigidOnPlates (body h) (domain h) fold m) (p : Plate) :
    ∀ x ∈ region h p, ∀ y ∈ region h p,
      dist (m (paperAt h p x)) (m (paperAt h p y)) =
      dist (fold (paperAt h p x)) (fold (paperAt h p y)) := by
  have hi : MapsTo (paperAt h p) (region h p) (domain h) := fun _ hz => ⟨_,hz,rfl⟩
  apply extend_dist (region_dense hh p)
    (hm.comp (paper_cont h p).continuousOn hi) (hf.cont.comp (paper_cont h p).continuousOn hi)
  obtain ⟨he,hf'⟩ := facet_spec hh p
  intro x hx y hy
  exact hr (facet h p) he hf' (patch h p) (patch_connected hh p).isPreconnected
    (patch_sub h p) (on_facet hh hf p) _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩

def pull (h : ℝ) (m : Paper → Space) (z : Label) : Pt := p3.symm (m (flatLabel h z))

theorem pull_pose (hh : 0 < h) (hf : Chart h fold)
    {m : Paper → Space} (hm : ContinuousOn m (domain h))
    (hr : RigidOnPlates (body h) (domain h) fold m)
    (ho : WithoutOverlap (domain h) m) : Pose h (pull h m) := by
  refine ⟨?_,?_,?_⟩
  · intro p x y X Y hx hX
    change Panel.dist2 (p3.symm (m (paperAt h p (x,y)))) (p3.symm (m (paperAt h p (X,Y)))) = _
    rw [dist_back,rigid_distance hh hf hm hr p (x,y) hx (X,Y) hX,orig_dist hh hf p hx hX]
  · intro a b hab
    have he : flatLabel h a = flatLabel h b := by
      unfold flatLabel
      rw [hab.eval (spread_rigid h)]
    unfold pull
    rw [he]
  · intro a ha b hb he
    have ham : flatLabel h a ∈ interior (domain h) := by rw [hf.inside]; exact ⟨_,ha,rfl⟩
    have hbm : flatLabel h b ∈ domain h := ⟨_,inside_sheet h hb,rfl⟩
    exact label_inj hh ha hb (ho _ ham _ hbm (p3.symm.injective he))

/-- The pullback uses no assumption about the endpoint placement. -/
theorem pull_motion (hh : 0 < h) (hf : Chart h fold) {target : Paper → Space}
    (hm : HasBlooming (body h) (domain h) fold target) :
    ∃ g : ℝ → Label → Pt, Motion h g ∧
      Congruent h (g 0) (place (origin h)) ∧ EqOn (g 1) (pull h target) (sheet h) := by
  obtain ⟨m,hc,h₀,h₁,hp⟩ := hm
  have e₀ (a : Label) (ha : a ∈ sheet h) : pull h (m 0) a = place (origin h) a := by
    unfold pull
    rw [h₀ (show flatLabel h a ∈ domain h from ⟨a,ha,rfl⟩),hf.eval _ ha,
      foldedLabel,p3.symm_apply_apply]
  refine ⟨fun t => pull h (m t),⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have hcm : ContinuousOn (fun t => m t (flatLabel h z)) interval :=
      hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ ht => ⟨ht,⟨_,hz,rfl⟩⟩)
    exact p3.symm.continuous.comp_continuousOn hcm
  · intro t ht
    have hcm : ContinuousOn (m t) (domain h) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)
    exact pull_pose hh hf hcm (hp t ht).1 (hp t ht).2
  · intro a ha b hb
    dsimp only
    rw [e₀ a ha,e₀ b hb]
  · intro a ha
    dsimp only [pull]
    rw [h₁ (show flatLabel h a ∈ domain h from ⟨a,ha,rfl⟩)]

theorem material_of_bloom (hh : 0 < h) (hf : Chart h fold)
    (hm : HasBlooming (body h) (domain h) fold flat) : MaterialBloom h := by
  obtain ⟨g,hg,h₀,h₁⟩ := pull_motion hh hf hm
  refine ⟨g,hg,h₀,?_⟩
  have he (a : Label) (ha : a ∈ sheet h) : g 1 a = place (spread h) a := by
    rw [h₁ ha, pull, flat_eval, p3.symm_apply_apply]
  intro a ha b hb
  rw [he a ha,he b hb]

end Prism.Oma
