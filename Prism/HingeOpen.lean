module

public import Prism.HalfPanels

@[expose] public noncomputable section
namespace Prism.Oma
open Set Filter Topology Poly Material

variable {i : Side} {h d x y : ℝ}

theorem xy_b (h x y : ℝ) : xy h (.b x y) = (x,y) := rfl
theorem xy_e (h : ℝ) (i : Side) (d y : ℝ) : xy h (.e i d y) = G i (-d) y := by
  rw [xy_owner]; change G i (-0-d) y = _; rw [neg_zero,zero_sub]
theorem xy_u (h : ℝ) (i : Side) (x y : ℝ) : xy h (.u i x y) = G i (-h-x) y := by
  rw [xy_owner]; rfl
theorem xy_f (h : ℝ) (i : Side) (x d : ℝ) : xy h (.f i x d) = G i (-h-x) (-d) := by
  rw [xy_owner]; change G i (-h-x) (-0-d) = _; rw [neg_zero,zero_sub]
theorem xy_l (h : ℝ) (i : Side) (x y : ℝ) : xy h (.l i x y) = G i (-h-x) (-h-y) := by
  rw [xy_owner]; rfl

theorem Eopen (hd : d ∈ Icc 0 h) (hy : eMark (mate i) y) :
    xy h (.e i d y) ∈ interior (layout h) := by
  let c := draw h (.e i)
  have hc : ∀ z : plane, c z = G i (-z.1) z.2 :=
    fun z => (xy_at h (.e i) z).symm.trans (xy_e h _ _ _)
  have he : xy h (.e i d y) = c (d,y) := xy_at h (.e i) (d,y)
  rw [he,← mem_preimage,Homeomorph.preimage_interior,mem_interior_iff_mem_nhds]
  have ha : ∀ᶠ z : plane in 𝓝 (d,y), z.1 < 0 → c z ∈ layout h := by
    rcases hd.1.eq_or_lt with he|hl
    · subst d
      have ht : Tendsto (fun z : plane => (z.2,-z.1)) (𝓝 (0,y)) (𝓝 (y,0)) := by
        simpa using (show Continuous (fun z : plane => (z.2,-z.1)) by fun_prop).tendsto (0,y)
      have hn := nearE (p := root) (lower_certified none) (rim_E (mate i)).1 hy
      filter_upwards [ht.eventually hn] with z hz
      intro hx
      rw [hc,← swapG]
      exact ⟨.b _ _,hz (neg_nonneg.mpr hx.le),rfl⟩
    filter_upwards [(continuous_fst.tendsto ((d,y) : plane)).eventually_const_lt hl] with z hz
    exact fun h => (h.not_ge hz.le).elim
  have hb : ∀ᶠ z : plane in 𝓝 (d,y), h < z.1 → c z ∈ layout h := by
    rcases hd.2.eq_or_lt with he|hl
    · subst d
      have ht : Tendsto (fun z : plane => (z.2,z.1-h)) (𝓝 (h,y)) (𝓝 (y,0)) := by
        simpa using (show Continuous (fun z : plane => (z.2,z.1-h)) by fun_prop).tendsto (h,y)
      have hr := (rim_E (mate i)).2
      rw [mateMate] at hr
      have hn := nearE (upper_certified i) hr hy
      filter_upwards [ht.eventually hn] with z hz
      intro hx
      refine ⟨.u i (z.1-h) z.2,?_,?_⟩
      · have := hz (sub_nonneg.mpr hx.le)
        rw [swapG] at this; exact this
      rw [hc,xy_u,show -h-(z.1-h) = -z.1 by ring]
    filter_upwards [(continuous_fst.tendsto ((d,y) : plane)).eventually_lt_const hl] with z hz
    exact fun h => (h.not_ge hz.le).elim
  have ht := (continuous_snd.tendsto ((d,y) : plane)).eventually
    (isOpen_Ioo.eventually_mem ((endsE _).2.2 y |>.mpr hy))
  filter_upwards [ha,hb,ht] with z az bz hz
  rcases lt_or_ge z.1 0 with hz'|hz'
  · exact az hz'
  rcases lt_or_ge h z.1 with h1|h1
  · exact bz h1
  exact ⟨.e i z.1 z.2,⟨⟨hz',h1⟩,(endsE _).2.1 _ |>.mp (Ioo_subset_Icc_self hz)⟩,
    xy_at h (.e i) z⟩

theorem Fopen (hd : d ∈ Icc 0 h) (hMark : fMark i x) :
    xy h (.f i x d) ∈ interior (layout h) := by
  let c := draw h (.f i)
  have hc : ∀ z : plane, c z = G i (-h-z.1) (-z.2) :=
    fun z => (xy_at h (.f i) z).symm.trans (xy_f h i z.1 z.2)
  have he : xy h (.f i x d) = c (x,d) := xy_at h (.f i) (x,d)
  rw [he,← mem_preimage,Homeomorph.preimage_interior,mem_interior_iff_mem_nhds]
  have ha : ∀ᶠ z : plane in 𝓝 (x,d), z.2 < 0 → c z ∈ layout h := by
    rcases hd.1.eq_or_lt with he|hl
    · subst d
      have ht : Tendsto (fun z : plane => (z.1,-z.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
        simpa using (show Continuous (fun z : plane => (z.1,-z.2)) by fun_prop).tendsto (x,0)
      have hn := nearF (upper_certified i) (rim_F i).2 hMark
      filter_upwards [ht.eventually hn] with z hz
      intro hD
      rw [hc]
      exact ⟨.u i z.1 (-z.2),hz (neg_nonneg.mpr hD.le),xy_u h i _ _⟩
    filter_upwards [(continuous_snd.tendsto ((x,d) : plane)).eventually_const_lt hl] with z hz
    exact fun h => (h.not_ge hz.le).elim
  have hb : ∀ᶠ z : plane in 𝓝 (x,d), h < z.2 → c z ∈ layout h := by
    rcases hd.2.eq_or_lt with he|hl
    · subst d
      have ht : Tendsto (fun z : plane => (z.1,z.2-h)) (𝓝 (x,h)) (𝓝 (x,0)) := by
        simpa using (show Continuous (fun z : plane => (z.1,z.2-h)) by fun_prop).tendsto (x,h)
      have hn := nearF (p := L i) (lower_certified (some i)) (rim_F i).1 hMark
      filter_upwards [ht.eventually hn] with z hz
      intro hD
      refine ⟨.l i z.1 (z.2-h),?_,?_⟩
      · have := hz (sub_nonneg.mpr hD.le)
        exact this
      rw [hc,xy_l,show -h-(z.2-h) = -z.2 by ring]
    filter_upwards [(continuous_snd.tendsto ((x,d) : plane)).eventually_lt_const hl] with z hz
    exact fun h => (h.not_ge hz.le).elim
  have ht := (continuous_fst.tendsto ((x,d) : plane)).eventually
    (isOpen_Ioo.eventually_mem ((endsF _).2.2 x |>.mpr hMark))
  filter_upwards [ha,hb,ht] with z az bz hz
  rcases lt_or_ge z.2 0 with hz'|hz'
  · exact az hz'
  rcases lt_or_ge h z.2 with h1|h1
  · exact bz h1
  exact ⟨.f i z.1 z.2,⟨(endsF _).2.1 _ |>.mp (Ioo_subset_Icc_self hz),hz',h1⟩,
    xy_at h (.f i) z⟩

end Prism.Oma
