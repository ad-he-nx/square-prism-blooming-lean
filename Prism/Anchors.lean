module

public import Prism.Isometry

/-! Any nonempty relatively open piece of a planar panel supplies three
fixed material anchors, with no assumption that the panel is convex. -/
@[expose] public noncomputable section
namespace Prism.Panel
open Set

variable {D : ℝ → ℝ → Prop}

theorem anchors_of_interior
    (h : (interior {z : ℝ × ℝ | D z.1 z.2}).Nonempty) : Nonempty (Triangle D) := by
  obtain ⟨⟨a,b⟩,hab⟩ := h
  have ho : D a b := interior_subset hab
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hab)
  have hd : 0 < r/2 := half_pos hr
  refine ⟨⟨a,b,r/2,hd.ne',ho,?_,?_⟩⟩
  · have hm : (a+r/2,b) ∈ Metric.ball (a,b) r := by
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left,
        sub_self, abs_zero, abs_of_pos hd, max_lt_iff]
      exact ⟨half_lt_self hr,hr⟩
    exact hball hm
  · have hm : (a,b+r/2) ∈ Metric.ball (a,b) r := by
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left,
        sub_self, abs_zero, abs_of_pos hd, max_lt_iff]
      exact ⟨hr,half_lt_self hr⟩
    exact hball hm

theorem anchors_of_box {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, D x y) : Nonempty (Triangle D) := by
  apply anchors_of_interior
  have hs : Ioo a b ×ˢ Ioo c d ⊆ {z : ℝ × ℝ | D z.1 z.2} := fun _ hz => h _ hz.1 _ hz.2
  have h₁ : (Ioo a b).Nonempty := exists_between hab
  have h₂ : (Ioo c d).Nonempty := exists_between hcd
  exact (h₁.prod h₂).mono
    (interior_maximal hs (isOpen_Ioo.prod isOpen_Ioo))

end Prism.Panel
