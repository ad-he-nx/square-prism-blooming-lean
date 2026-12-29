module

public import Prism.Limits
public import Prism.Remote

@[expose] public noncomputable section
namespace Prism.Limits
open Set Filter Topology
variable {ι : Type} {u : Ultrafilter ι} {ε : ι → ℝ} {a : Bool}

theorem chooseTime {b : ι → ℝ → Prop} (h : ∀ᶠ n in (u : Filter ι), ∃ t, b n t) :
    ∃ t : ι → ℝ, ∀ᶠ n in (u : Filter ι), b n (t n) := by
  classical
  refine ⟨fun n => if h : ∃ t, b n t then h.choose else 0,?_⟩
  filter_upwards [h] with n hn
  rw [dite_eq_left hn]; exact hn.choose_spec

theorem badActive {p q v : ι → Step}
    (he : Tendsto ε (u : Filter ι) (𝓝 0))
    (ok : ∀ᶠ n in (u : Filter ι), (p n).OK (ε n) ∧ (q n).OK (ε n) ∧ (v n).OK (ε n))
    (hh : ∀ᶠ n in (u : Filter ι), (p n).t.u ≤ cut ∧ (v n).t.u ≤ cut ∧
      (q n).t.u ≤ 1 ∧ (q n).t.s ≤ 1/10 ∧
      ((v n).t.u = cut ∨ (q n).t.s = 1/10 ∨ ((p n).t.u = cut ∧ 20*S ≤ (q n).t.s)) ∧
      0 ≤ remoteMark a (p n) (q n) (v n)) : False := by
  obtain ⟨P,hP,hp⟩ := stepLimit (p := p) u he (ok.mono fun _ h => h.1)
  obtain ⟨Q,hQ,hq⟩ := stepLimit (p := q) u he (ok.mono fun _ h => h.2.1)
  obtain ⟨V,hV,hv⟩ := stepLimit (p := v) u he (ok.mono fun _ h => h.2.2)
  have bar : V.u = cut ∨ Q.s = 1/10 ∨ (P.u = cut ∧ 20*S ≤ Q.s) := by
    have hc := hh.mono fun _ h => h.2.2.2.2.1
    rcases Ultrafilter.eventually_or.mp hc with h1|h2
    · exact .inl (tendsto_nhds_unique_of_eventuallyEq (uLim hv) tendsto_const_nhds h1)
    right
    rcases Ultrafilter.eventually_or.mp h2 with h3|h4
    · exact .inl (tendsto_nhds_unique_of_eventuallyEq (sLim hq) tendsto_const_nhds h3)
    exact .inr ⟨tendsto_nhds_unique_of_eventuallyEq (uLim hp) tendsto_const_nhds
        (h4.mono fun _ h => h.1), ge_of_tendsto (sLim hq) (h4.mono fun _ h => h.2)⟩
  have hn := remote_start hp hq hv hP hQ hV
    (le_of_tendsto (uLim hp) (hh.mono fun _ h => h.1))
    (le_of_tendsto (uLim hv) (hh.mono fun _ h => h.2.1))
    (le_of_tendsto (uLim hq) (hh.mono fun _ h => h.2.2.1))
    (le_of_tendsto (sLim hq) (hh.mono fun _ h => h.2.2.2.1)) bar a
  obtain ⟨n,h1,h2⟩ := (hn.and hh).exists
  exact h1.not_ge h2.2.2.2.2.2

end Prism.Limits
