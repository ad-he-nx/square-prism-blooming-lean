module

public import Prism.Exclusion
public import Prism.RemoteLimit
public import Prism.Timing
public import Prism.Forcing

/-! No continuous family of the prescribed motions is presumed. We choose
independent paths, one at each of arbitrarily small errors. -/
@[expose] public noncomputable section
namespace Prism
open Set Filter Topology AngleTest Limits

variable {ι : Type} {u : Ultrafilter ι} {ε h : ι → ℝ} {D : Tiles}

theorem obstructionAt (hd : Patches D) (he : Tendsto ε (u : Filter ι) (𝓝 0))
    (m : ∀ n, Trajectory D (h n) (ε n)) {i : Side} {a : Bool} {T : ι → ℝ}
    (hh : ∀ᶠ n in (u : Filter ι), Hit (m n) i a (T n)) : False := by
  let p n := (m n).upper i (T n)
  let q n := (m n).lower i (T n)
  let r n := (m n).upper (mate i) (T n)
  let v n := (m n).upper (other i a) (T n)
  have ok : ∀ᶠ n in (u : Filter ι), (p n).OK (ε n) ∧ (q n).OK (ε n) ∧
      (r n).OK (ε n) ∧ (v n).OK (ε n) := by
    filter_upwards [hh] with n hn
    exact ⟨(m n).okU _ _ hn.1,(m n).okL _ _ hn.1,(m n).okU _ _ hn.1,(m n).okU _ _ hn.1⟩
  have safe : ∀ᶠ n in (u : Filter ι), Safe D i a (p n) (q n) (r n) (v n) :=
    hh.mono fun n hn => (m n).safe i a (T n) hn.1
  obtain ⟨P,hP,hp⟩ := stepLimit (p := p) u he (ok.mono fun _ h => h.1)
  obtain ⟨Q,hQ,hq⟩ := stepLimit (p := q) u he (ok.mono fun _ h => h.2.1)
  obtain ⟨R,hR,hr⟩ := stepLimit (p := r) u he (ok.mono fun _ h => h.2.2.1)
  obtain ⟨V,hV,hv⟩ := stepLimit (p := v) u he (ok.mono fun _ h => h.2.2.2)
  have pu : P.u = cut := tendsto_nhds_unique_of_eventuallyEq (uLim hp) tendsto_const_nhds
    (hh.mono fun _ h => h.2.1)
  obtain ⟨pc,ps⟩ := atTurn hP pu
  have ru := ge_of_tendsto (uLim hr) (hh.mono fun _ h => h.2.2.1)
  have vu := le_of_tendsto (uLim hv) (hh.mono fun _ h => h.2.2.2.1)
  have h1 := force_partner hd hp hr safe pc ps hR ru
  have hre := (uLim hr).eventually_const_lt (show 0.99 < R.u by linarith)
  have h2 : 1 ≤ Q.u := by
    by_contra! h
    have low : Q.s < 1/10 := by
      by_contra! hf
      exact h.not_ge (force_lower hd hp hq safe pc ps hQ h.le hf)
    have hend := remote_end hd hp hq hv safe pc ps hQ hV vu h.le low.le
      (force_adjacent hd hp hv safe pc ps hV vu)

    have hactive : ∀ᶠ n in (u : Filter ι), ∃ t ∈ interval,
        ((m n).upper i t).t.u ≤ cut ∧ ((m n).upper (other i a) t).t.u ≤ cut ∧
        ((m n).lower i t).t.u ≤ 1 ∧ ((m n).lower i t).t.s ≤ 1/10 ∧
        (((m n).upper (other i a) t).t.u = cut ∨ ((m n).lower i t).t.s = 1/10 ∨
         (((m n).upper i t).t.u = cut ∧ 20*S ≤ ((m n).lower i t).t.s)) ∧
        0 ≤ remoteMark a ((m n).upper i t) ((m n).lower i t) ((m n).upper (other i a) t) := by
      filter_upwards [hh,hre,hend,(uLim hq).eventually_lt_const h,
        (sLim hq).eventually_lt_const low] with n hn rn endn qn sn
      exact (hit_phase hd hn rn.le).2 qn.le sn.le endn
    obtain ⟨t,ht⟩ := chooseTime hactive
    refine badActive (p := fun n => (m n).upper i (t n)) (q := fun n => (m n).lower i (t n))
      (v := fun n => (m n).upper (other i a) (t n)) (a := a) he ?_ (ht.mono fun _ h => h.2)
    filter_upwards [ht] with n hn
    exact ⟨(m n).okU _ _ hn.1,(m n).okL _ _ hn.1,(m n).okU _ _ hn.1⟩
  have hphase : ∀ᶠ n in (u : Filter ι),
      UpperGood (q n).t (r n).t (mark (p n) (q n) (r n)) := by
    filter_upwards [hh,hre] with n hn rn
    exact (hit_phase hd hn rn.le).1
  have s : Endgame.Setting D i a (u : Filter ι) p q r v P Q R :=
    ⟨hd,hp,hq,hr,safe,ok.mono fun _ h => ⟨h.1.unit,h.2.1.unit,h.2.2.1.unit⟩,pc,ps,hQ,hR⟩
  exact Endgame.exclude s (phase_end hp hq hr hQ hR pc ps h2 h1 hphase)

theorem obstruction (hd : Patches D) (he : Tendsto ε (u : Filter ι) (𝓝 0))
    (m : ∀ n, Trajectory D (h n) (ε n)) : False := by
  have h0 : ∀ᶠ n in (u : Filter ι), ∃ i a T, Hit (m n) i a T :=
    Eventually.of_forall fun n => hit_exists (m n)
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h0
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp hi
  obtain ⟨T,ht⟩ := chooseTime ha
  exact obstructionAt hd he m ht

theorem uniformObstruction (hd : Patches D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε h : ℝ, ε < δ → ¬ Nonempty (Trajectory D h ε) := by
  classical
  by_contra! h
  have h' : ∀ d : ℝ, ∃ ε H : ℝ, ε < (if 0 < d then d else 1) ∧ Nonempty (Trajectory D H ε) :=
    fun d => h _ (by split <;> first | assumption | norm_num)
  choose e H he using h'
  let m := fun d => (he d).2.some
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero' (g := fun d => d) _ _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards with d
      have hh := (m d).okU (false,false) 0 ⟨le_rfl,zero_le_one⟩
      exact (abs_nonneg _).trans hh.hx
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (show e d < d by simpa [show 0 < d from hd] using (he d).1).le
  exact obstruction (u := u) hd (hl.mono_left (Ultrafilter.of_le _)) m

end Prism
