module

public import Prism.Trajectory

/-! Compactness at a chosen time, without any bound on the speed of the hinges. -/
@[expose] public noncomputable section
namespace Prism.Limits
open Set Filter Topology

variable {ι : Type} {l : Filter ι} [l.NeBot] {p : ι → Step} {P : Turn}

theorem boundLimit {f : ι → ℝ} (u : Ultrafilter ι) {x y : ℝ}
    (h : ∀ᶠ n in (u : Filter ι), f n ∈ Icc x y) :
    ∃ z, Tendsto f (u : Filter ι) (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map f u)
    (show (Ultrafilter.map f u : Filter ℝ) ≤ 𝓟 (Icc x y) by
      rw [Ultrafilter.coe_map,le_principal_iff]; exact h)
  exact ⟨z,by rw [Ultrafilter.coe_map] at hz; exact hz⟩

omit [l.NeBot] in
theorem limitZero {x ε : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (h : ∀ᶠ n in l, |x n| ≤ ε n) :
    Tendsto x l (𝓝 0) := by
  have hn := he.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn he
    (h.mono fun _ hx => (abs_le.mp hx).1) (h.mono fun _ hx => (abs_le.mp hx).2)

omit [l.NeBot] in
theorem limitError {x y ε : ι → ℝ} {a : ℝ} (he : Tendsto ε l (𝓝 0)) (hy : Tendsto y l (𝓝 a))
    (h : ∀ᶠ n in l, |x n-y n| ≤ ε n) : Tendsto x l (𝓝 a) := by
  have hh := (limitZero (x := fun n => x n-y n) he h).add hy
  simpa only [sub_add_cancel,zero_add] using hh

theorem limitValid {w : ι → Turn} (ht : Tendsto w l (𝓝 P))
    (h : ∀ᶠ n in l, (w n).Valid) : P.Valid := by
  have hu : Tendsto (fun n => (w n).u) l (𝓝 P.u) := ht.fst_nhds
  have hc : Tendsto (fun n => (w n).c) l (𝓝 P.c) := ht.snd_nhds.fst_nhds
  have hs : Tendsto (fun n => (w n).s) l (𝓝 P.s) := ht.snd_nhds.snd_nhds
  have he : P.c^2+P.s^2 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq ((hc.pow 2).add (hs.pow 2))
      tendsto_const_nhds (h.mono fun _ hv => hv.unit)
  have f : P.u < 2 → P.c = 1-P.u ∧ 0 ≤ P.s := by
    intro hp
    have hh := (h.and (hu.eventually_lt_const hp)).mono fun _ hv => hv.1.first hv.2.le
    exact ⟨tendsto_nhds_unique_of_eventuallyEq hc (tendsto_const_nhds.sub hu)
      (hh.mono fun _ ha => ha.1),ge_of_tendsto hs (hh.mono fun _ ha => ha.2)⟩
  have g : 2 < P.u → P.c = P.u-3 ∧ P.s ≤ 0 := by
    intro hp
    have hh := (h.and (hu.eventually_const_lt hp)).mono fun _ hv => hv.1.second hv.2.le
    exact ⟨tendsto_nhds_unique_of_eventuallyEq hc (hu.sub tendsto_const_nhds)
      (hh.mono fun _ ha => ha.1),le_of_tendsto hs (hh.mono fun _ ha => ha.2)⟩
  have z : P.u = 2 → P.c = -1 ∧ P.s = 0 := by
    intro hp
    have hx : Tendsto (fun n => |(w n).u-2|-1) l (𝓝 (-1)) := by
      simpa only [hp,sub_self,abs_zero,zero_sub] using
        (((hu.sub (tendsto_const_nhds (x := (2:ℝ)))).abs).sub (tendsto_const_nhds (x := (1:ℝ))))
    have heq : P.c = -1 := by
      apply tendsto_nhds_unique_of_eventuallyEq hc hx
      filter_upwards [h] with n hn
      rcases le_total (w n).u 2 with he'|he'
      · rw [abs_of_nonpos (sub_nonpos.mpr he')]; linarith [(hn.first he').1]
      rw [abs_of_nonneg (sub_nonneg.mpr he')]; linarith [(hn.second he').1]
    exact ⟨heq, by rw [heq] at he; nlinarith⟩
  refine ⟨isClosed_Icc.mem_of_tendsto hu (h.mono fun _ hv => hv.hu),he,?_,?_⟩
  · intro hup; rcases hup.eq_or_lt with hh|hh
    · obtain ⟨a,b⟩ := z hh; constructor <;> linarith
    exact f hh
  intro hup; rcases hup.eq_or_lt with hh|hh
  · obtain ⟨a,b⟩ := z hh.symm; constructor <;> linarith
  exact g hh

theorem stepLimit (u : Ultrafilter ι) {ε : ι → ℝ} (he : Tendsto ε (u : Filter ι) (𝓝 0))
    (h : ∀ᶠ n in (u : Filter ι), (p n).OK (ε n)) :
    ∃ P : Turn, P.Valid ∧ Tendsto p (u : Filter ι) (𝓝 (pureStep P)) := by
  have hu := h.mono fun _ hv => hv.valid.hu
  have hc : ∀ᶠ n in (u : Filter ι), (p n).t.c ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [h] with n hn
    constructor <;> nlinarith [hn.valid.unit,sq_nonneg (p n).t.s]
  have hs : ∀ᶠ n in (u : Filter ι), (p n).t.s ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [h] with n hn
    constructor <;> nlinarith [hn.valid.unit,sq_nonneg (p n).t.c]
  obtain ⟨U,tu⟩ := boundLimit (f := fun n => (p n).t.u) u hu
  obtain ⟨C,tc⟩ := boundLimit (f := fun n => (p n).t.c) u hc
  obtain ⟨S,ts⟩ := boundLimit (f := fun n => (p n).t.s) u hs
  have ht : Tendsto (fun n => (p n).t) (u : Filter ι) (𝓝 ((U,C,S) : Turn)) :=
    tu.prodMk_nhds (tc.prodMk_nhds ts)
  have tc' := limitError (x := fun n => (p n).c) he tc (h.mono fun _ hv => hv.hc)
  have ts' := limitError (x := fun n => (p n).s) he ts (h.mono fun _ hv => hv.hs)
  have tx := limitZero (x := fun n => (p n).x) he (h.mono fun _ hv => hv.hx)
  have tz := limitZero (x := fun n => (p n).z) he (h.mono fun _ hv => hv.hz)
  exact ⟨(U,C,S),limitValid ht (h.mono fun _ hv => hv.valid),
    ht.prodMk_nhds ((tc'.prodMk_nhds ts').prodMk_nhds (tx.prodMk_nhds tz))⟩

omit [l.NeBot] in
theorem uLim (h : Tendsto p l (𝓝 (pureStep P))) :
    Tendsto (fun n => (p n).t.u) l (𝓝 P.u) := h.fst_nhds.fst_nhds

omit [l.NeBot] in
theorem sLim (h : Tendsto p l (𝓝 (pureStep P))) :
    Tendsto (fun n => (p n).t.s) l (𝓝 P.s) := h.fst_nhds.snd_nhds.snd_nhds

end Prism.Limits
