module

public import Prism.ForcingCore

/-! Limit exclusions at the three types of corner tests. -/
@[expose] public noncomputable section
namespace Prism
open Filter Topology AngleTest

variable {D : Tiles} {i : Side} {a : Bool}
variable {ι : Type} {l : Filter ι} [l.NeBot] {p q r v : ι → Step} {P Q R V : Turn}

/-- At the marked threshold in one branch, its partner cannot be between
the threshold and a right angle. -/
theorem force_partner (hd : Patches D)
    (hp : Tendsto p l (𝓝 (pureStep P))) (hr : Tendsto r l (𝓝 (pureStep R)))
    (hs : ∀ᶠ n in l, Safe D i a (p n) (q n) (r n) (v n))
    (hpc : P.c = C) (hps : P.s = S) (hrv : R.Valid) (hru : cut ≤ R.u) : 1 ≤ R.u := by
  by_contra! h
  obtain ⟨rc,rc',rs,rs'⟩ := laterTurn hrv hru h
  have hrp := lt_of_lt_of_le sPos rs
  obtain ⟨b, _ | _⟩ := i
  · obtain ⟨x,y,e,h0,h1⟩ := first_primary cLo cosBounds.2 rc rc' rs rs'
    obtain ⟨f,g,k,hf,hg,hk,hit⟩ := upperHit (x := x) (y := y) hp hr hrp (by rw [hps,e])
    rw [hpc] at hg
    have hc : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
    obtain ⟨n,hsn,hn,hu,hw⟩ := (hs.and (hit.and ((primaryH_eventually hf hc h0).and
      (primaryV_eventually hk hg h1)))).exists
    exact hsn.uu x (f n) (g n) (k n) (hd.primaryEven b _ _ hu) (hd.primaryOdd b _ _ hw) hn.1
  · obtain ⟨y,x,e,h0,h1⟩ := second_primary cLo cosBounds.2 rc rc' rs rs'
    obtain ⟨f,g,k,hf,hg,hk,hit⟩ := upperHit (x := x) (y := y) hp hr hrp (by rw [hps, e])
    rw [hpc] at hg
    have hc : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
    obtain ⟨n,hsn,hn,hu,hw⟩ := (hs.and (hit.and ((primaryH_eventually hg hk h0).and
      (primaryV_eventually hc hf h1)))).exists
    apply hsn.uu x (f n) (g n) (k n) _ _ hn.1
    · have h' := hd.primaryOdd b _ _ hw
      cases b <;> exact h'
    · have h' := hd.primaryEven b _ _ hu
      cases b <;> exact h'

/-- For the adjacent side at the other corner a much smaller residual
sine is forced. No condition on the opposite side is required. -/
theorem force_adjacent (hd : Patches D)
    (hp : Tendsto p l (𝓝 (pureStep P))) (hv : Tendsto v l (𝓝 (pureStep V)))
    (hs : ∀ᶠ n in l, Safe D i a (p n) (q n) (r n) (v n))
    (hpc : P.c = C) (hps : P.s = S) (hvv : V.Valid) (hvu : V.u ≤ cut) (ha : a = true) :
    V.s ≤ S/5 := by
  by_contra! h
  subst a
  obtain ⟨vc, vc',vs⟩ := earlyTurn hvv hvu h.le
  have vp : 0 < V.s := lt_trans (by norm_num [S]) h
  obtain ⟨b, _ | _⟩ := i
  · obtain ⟨x,y,e,h0,h1⟩ := second_other cLo cHi vc vc' h.le vs
    obtain ⟨f,g,k,hf,hg,hk,hit⟩ := upperHit (x := x) (y := y) hp hv vp (by rw [hps,e])
    rw [hpc] at hg
    have hc : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
    obtain ⟨n,hsn,hn,hu,hw⟩ := (hs.and (hit.and ((otherH_eventually hf hc h0).and
      (otherV_eventually hk hg h1)))).exists
    exact hsn.uf x (1-f n) (g n) (1-k n) (hd.otherEven b _ _ hu) (hd.otherOdd b _ _ hw) hn.2
  · obtain ⟨y,x,e,h0,h1⟩ := first_other cLo cHi vc vc' h.le vs
    obtain ⟨f,g,k,hf,hg,hk,hit⟩ := upperHit (x := x) (y := y) hp hv vp (by rw [hps,e])
    rw [hpc] at hg
    have hc : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
    obtain ⟨n,hsn,hn,hu,hw⟩ := (hs.and (hit.and ((otherH_eventually hg hk h0).and
      (otherV_eventually hc hf h1)))).exists
    apply hsn.uf x (1-f n) (g n) (1-k n) _ _ hn.2
    · have h' := hd.otherOdd (!b) _ _ hw
      cases b <;> simp only [uAt, G, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, sub_sub_cancel] at h' ⊢ <;> exact h'
    · have h' := hd.otherEven (!b) _ _ hu
      cases b <;> simp only [uAt, other, adj, G, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, sub_sub_cancel] at h' ⊢ <;> exact h'

/-- A lower plate with positive cosine and sine at least one tenth
would cross the fixed plate. -/
theorem force_lower (hd : Patches D)
    (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (hs : ∀ᶠ n in l, Safe D i a (p n) (q n) (r n) (v n))
    (hpc : P.c = C) (hps : P.s = S) (hqv : Q.Valid) (hqu : Q.u ≤ 1) (hqs : 1/10 ≤ Q.s) :
    1 ≤ Q.u := by
  by_contra! h
  obtain ⟨qc,_⟩ := hqv.first (hqu.trans (by norm_num))
  have qcpos : 0 < Q.c := by linarith
  have qchi : Q.c ≤ 1 := by linarith [hqv.hu.1]
  have qshi : Q.s ≤ 1 := by nlinarith [hqv.unit, sq_nonneg Q.c]
  have qlo : 0.1 ≤ Q.s := by linarith
  obtain ⟨x,y,e,h0,h1⟩ := lower i.2 cLo cosBounds.2 qcpos qchi qlo qshi
  have hcp : 0 < P.c := by rw [hpc]; linarith [cLo]
  obtain ⟨f,g,k,hf,hg,hk,hit⟩ := lowerHit (x := x) (y := y) hp hq (by linarith) hcp
    (by rw [hpc,hps,e])
  rw [hpc,hps] at hg
  have hc : Tendsto (fun _ : ι => x) l (𝓝 x) := tendsto_const_nhds
  obtain ⟨n,hsn,hn,hu,hw⟩ := (hs.and (hit.and ((lowerTip_eventually hc hf h0).and
    (lowerRoot_eventually hg hk h1)))).exists
  exact hsn.lb x (f n) (g n) (k n) (hd.tip i _ _ hu) (hd.root i _ _ hw) hn

end Prism
