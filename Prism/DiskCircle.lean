module

public import Prism.DiskArc

/-! A pair of arcs with disjoint interiors and common endpoints covers the
circle. Otherwise both arcs cross the same intermediate coordinate in the
chart based at an omitted point. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Function

private theorem middle {f : U → ℝ} (hf : Continuous f) (hn : f 0 ≠ f 1) :
    ∃ t : U, f t = (f 0 + f 1)/2 ∧ t ≠ 0 ∧ t ≠ 1 := by
  have hr : (f 0 + f 1)/2 ∈ f '' Icc (0:U) 1 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact intermediate_value_Icc zero_le_one hf.continuousOn ⟨by linarith,by linarith⟩
    · exact intermediate_value_Icc' zero_le_one hf.continuousOn ⟨by linarith,by linarith⟩
  obtain ⟨t,_,he⟩ := hr
  refine ⟨t,he,?_,?_⟩
  · intro ht; subst t; apply hn; linarith
  · intro ht; subst t; apply hn; linarith

theorem Companion.surj {f g : U → Rim} (c : Companion f g) (hf : Continuous f)
    (hi : Injective f) : Surjective (Sum.elim f g) := by
  intro p
  by_contra hn
  have af : ∀ t, f t ≠ p := fun t he => hn ⟨Sum.inl t,he⟩
  have ag : ∀ t, g t ≠ p := fun t he => hn ⟨Sum.inr t,he⟩
  have cf : Continuous (coord p ∘ f) := continuous_iff_continuousAt.mpr fun t =>
    (coord_cont (af t)).comp hf.continuousAt
  have cg : Continuous (coord p ∘ g) := continuous_iff_continuousAt.mpr fun t =>
    (coord_cont (ag t)).comp c.cont.continuousAt
  obtain ⟨t,ht,ht0,ht1⟩ := middle cf ((coord_inj p).comp hi |>.ne zero_ne_one)
  obtain ⟨s,hs,_⟩ := middle cg ((coord_inj p).comp c.inj |>.ne zero_ne_one)
  simp only [comp_apply,c.zero,c.one] at ht hs
  rcases (c.meet t s).mp (coord_inj p (ht.trans hs.symm)) with a|a
  · exact ht0 a.1
  · exact ht1 a.1

theorem circle_match {f g : U → Rim} (hf : Continuous f) (hi : Injective f)
    (hg : Continuous g) (hj : Injective g) : ∃ e : Rim ≃ₜ Rim, ∀ t, e (f t) = g t := by
  obtain ⟨f',c⟩ := companion hf hi
  obtain ⟨g',d⟩ := companion hg hj
  have same : ∀ a b, Sum.elim f f' a = Sum.elim f f' b ↔ Sum.elim g g' a = Sum.elim g g' b := by
    rintro (a|a) (b|b)
    · exact hi.eq_iff.trans hj.eq_iff.symm
    · exact (c.meet _ _).trans (d.meet _ _).symm
    · exact eq_comm.trans (((c.meet b a).trans (d.meet b a).symm).trans eq_comm)
    · exact c.inj.eq_iff.trans d.inj.eq_iff.symm
  obtain ⟨e,he⟩ := descend (hf.sumElim c.cont) (hg.sumElim d.cont)
    (c.surj hf hi) (d.surj hg hj) same
  exact ⟨e,fun t => he (Sum.inl t)⟩

end Prism.Disk
