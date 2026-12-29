module

public import Prism.Base

/-! Compact time intervals isolate a final approach to a level set.
No coordinate of a motion is assumed to be monotone. -/
@[expose] public noncomputable section
namespace Prism.MotionTimes
open Set

variable {f g : ℝ → ℝ} {a b k : ℝ}

theorem compactLevel (hc : ContinuousOn f (Icc a b)) (k : ℝ) :
    IsCompact (Icc a b ∩ f ⁻¹' {k}) :=
  isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton) inter_subset_left

theorem firstLevel (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ k) (hb : k ≤ f b) :
    ∃ T ∈ Icc a b, f T = k ∧ ∀ t ∈ Ico a T, f t < k := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hc (show k ∈ Icc (f a) (f b) from ⟨ha,hb⟩)
  obtain ⟨T,⟨hT,eq⟩,le⟩ := (compactLevel hc k).exists_isLeast ⟨x,hx,he⟩
  refine ⟨T,hT,eq,?_⟩
  intro t ht
  by_contra! h
  have hb' := ht.2.le.trans hT.2
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl hb'))
    (show k ∈ Icc (f a) (f t) from ⟨ha,h⟩)
  exact (hu.2.trans_lt ht.2).not_ge (le ⟨⟨hu.1,hu.2.trans hb'⟩,hu'⟩)

theorem lastOrLeft {A : Set ℝ} (hab : a ≤ b) (hc : IsCompact A) (hs : A ⊆ Icc a b) :
    ∃ t ∈ Icc a b, (t = a ∨ t ∈ A) ∧ ∀ x ∈ A, x ≤ t := by
  obtain ⟨t,ht,le⟩ := (hc.insert a).exists_isGreatest (insert_nonempty a A)
  refine ⟨t,?_,ht,fun x hx => le (mem_insert_of_mem _ hx)⟩
  rcases ht with e | h
  · exact e.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  · exact hs h

/-- After the last encounter with the portion of the level set where the
partner is small, the primary coordinate cannot exceed the level. -/
theorem primary (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hd : ContinuousOn g (Icc a b))
    (hf : f b = k) (hg : k < g b) (hprior : ∀ t ∈ Ico a b, f t < k ∨ g t < k) :
    ∃ L ∈ Icc a b, (L = a ∨ f L = k ∧ g L ≤ k) ∧ ∀ t ∈ Icc L b, f t ≤ k := by
  have closed : IsClosed (Icc a b ∩ g ⁻¹' Iic k) :=
    hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨L,hL,hleft,le⟩ := lastOrLeft hab ((compactLevel hc k).inter_right closed)
    (fun _ hx => hx.1.1)
  refine ⟨L,hL,hleft.imp_right (fun h => ⟨h.1.2,h.2.2⟩),?_⟩
  intro t ht
  by_contra! h
  have hat := hL.1.trans ht.1
  have htb : t < b := ht.2.lt_of_ne (by intro e; exact h.ne (e ▸ hf).symm)
  have ht' := (hprior t ⟨hat,htb⟩).resolve_left h.asymm
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht.2 (hd.mono (Icc_subset_Icc hat le_rfl))
    (show k ∈ Icc (g t) (g b) from ⟨ht'.le,hg.le⟩)
  have hsb : s < b := hs.2.lt_of_ne (by intro e; subst s; exact hg.ne eq.symm)
  have hs' := (hprior s ⟨hat.trans hs.1,hsb⟩).resolve_right (not_lt.mpr eq.ge)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hs.1 (hc.mono (Icc_subset_Icc hat hs.2))
    (show k ∈ Icc (f s) (f t) from ⟨hs'.le,h.le⟩)
  have hau := hat.trans hu.1
  have hub := hu.2.trans_lt hsb
  have hu' := (hprior u ⟨hau,hub⟩).resolve_left (not_lt.mpr eu.ge)
  have htu : t < u := hu.1.lt_of_ne (by intro e; subst u; exact h.ne eu.symm)
  exact (ht.1.trans_lt htu).not_ge (le u ⟨⟨⟨hau,hub.le⟩,eu⟩,⟨hau,hub.le⟩,hu'.le⟩)

/-- Trace backwards to the last active constraint, or to the left endpoint. -/
theorem active (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hb : f b ≤ k) :
    ∃ s ∈ Icc a b, (s = a ∨ f s = k) ∧ ∀ t ∈ Icc s b, f t ≤ k := by
  obtain ⟨s,hs,he,le⟩ := lastOrLeft hab (compactLevel hc k) inter_subset_left
  refine ⟨s,hs,he.imp_right (fun h => h.2),?_⟩
  intro t ht
  by_contra! h
  have hat := hs.1.trans ht.1
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ht.2 (hc.mono (Icc_subset_Icc hat le_rfl))
    (show k ∈ Icc (f b) (f t) from ⟨hb,h.le⟩)
  have htu : t < u := hu.1.lt_of_ne (by intro e; subst u; exact h.ne eq.symm)
  exact (ht.1.trans_lt htu).not_ge (le u ⟨⟨hat.trans hu.1,hu.2⟩,eq⟩)

theorem maxCont {I : Set ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ContinuousOn (fun x => max (f x) (g x)) I :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

theorem minCont {I : Set ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ContinuousOn (fun x => min (f x) (g x)) I :=
  continuous_min.comp_continuousOn (hf.prodMk hg)

end Prism.MotionTimes
