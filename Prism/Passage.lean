module

public import Prism.Through

/-! Strict projection tests persist at small positive heights. -/
@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

variable {ι : Type} {l : Filter ι} {p q r v : ι → Step}
    {P Q R : Turn} {A : ι → Pt} {B : Pt} {x y : ι → ℝ} {X Y : ℝ}
    {D : Tiles} {i : Side} {a : Bool}

theorem upLim (hp : Tendsto p l (𝓝 (pureStep P))) (X Y : ℝ) :
    Tendsto (fun n => up (p n) X Y) l (𝓝 (up (pureStep P) X Y)) := by
  have hc : Continuous (fun z : Step => up z X Y) := by
    unfold up Step.c Step.s Step.x Step.z; fun_prop
  have t := hc.continuousAt.tendsto.comp hp
  exact t

theorem sideLim (hr : Tendsto r l (𝓝 (pureStep R)))
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun n => sideUp (r n) (x n) (y n)) l (𝓝 (sideUp (pureStep R) X Y)) := by
  have hc : Continuous (fun z : Step × ℝ × ℝ => sideUp z.1 z.2.1 z.2.2) := by
    unfold sideUp Step.c Step.s Step.x Step.z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hr.prodMk_nhds (hx.prodMk_nhds hy))
  exact t

theorem loLim (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (X : ℝ) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun n => lo (p n) (q n) X (y n)) l (𝓝 (lo (pureStep P) (pureStep Q) X Y)) := by
  have hc : Continuous (fun z : Step × Step × ℝ => lo z.1 z.2.1 X z.2.2) := by
    unfold lo Step.c Step.s Step.x Step.z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds hy))
  exact t

theorem bLim (hr : Tendsto r l (𝓝 (pureStep R))) (ha : Tendsto A l (𝓝 B)) :
    Tendsto (fun n => across (r n) (A n)) l (𝓝 (across (pureStep R) B)) := by
  have hc : Continuous (fun z : Step × Pt => across z.1 z.2) := by
    unfold across Step.c Step.s Step.x Step.z Pt.Y Pt.Z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hr.prodMk_nhds ha)
  exact t

theorem zLim (hr : Tendsto r l (𝓝 (pureStep R))) (ha : Tendsto A l (𝓝 B)) :
    Tendsto (fun n => height (r n) (A n)) l (𝓝 (height (pureStep R) B)) := by
  have hc : Continuous (fun z : Step × Pt => height z.1 z.2) := by
    unfold height Step.c Step.s Step.x Step.z Pt.Y Pt.Z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hr.prodMk_nhds ha)
  exact t

theorem dLim (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (ha : Tendsto A l (𝓝 B)) :
    Tendsto (fun n => dh (p n) (q n) (A n)) l (𝓝 (dh (pureStep P) (pureStep Q) B)) := by
  have hc : Continuous (fun z : Step × Step × Pt => dh z.1 z.2.1 z.2.2) := by
    unfold dh dz Step.c Step.s Step.x Step.z Pt.X Pt.Y Pt.Z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds ha))
  exact t

theorem rectLim {b c d e : ℝ} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (h : b < X ∧ X < c ∧ d < Y ∧ Y < e) :
    ∀ᶠ n in l, b < x n ∧ x n < c ∧ d < y n ∧ y n < e :=
  (hx.eventually_const_lt h.1).and ((hx.eventually_lt_const h.2.1).and
    ((hy.eventually_const_lt h.2.2.1).and (hy.eventually_lt_const h.2.2.2)))

theorem uLim (hr : Tendsto r l (𝓝 (pureStep R))) (ha : Tendsto A l (𝓝 B))
    (h : inboxU (pureStep R) B) : ∀ᶠ n in l, inboxU (r n) (A n) :=
  rectLim (show Tendsto (fun n => (A n).X) l (𝓝 B.X) from ha.fst_nhds) (bLim hr ha) h

theorem lLim (hp : Tendsto p l (𝓝 (pureStep P))) (hq : Tendsto q l (𝓝 (pureStep Q)))
    (ha : Tendsto A l (𝓝 B)) (h : inboxL (pureStep P) (pureStep Q) B) :
    ∀ᶠ n in l, inboxL (p n) (q n) (A n) := by
  have hc : Continuous (fun z : Step × Pt => dx z.1 z.2) := by
    unfold dx Step.c Step.s Step.x Step.z Pt.X Pt.Z; fun_prop
  have hd : Continuous (fun z : Step × Step × Pt => dy z.1 z.2.1 z.2.2) := by
    unfold dy dz Step.c Step.s Step.x Step.z Pt.X Pt.Y Pt.Z; fun_prop
  have t := hc.continuousAt.tendsto.comp (hp.prodMk_nhds ha)
  have w := hd.continuousAt.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds ha))
  exact rectLim (x := fun n => dx (p n) (A n)) (y := fun n => dy (p n) (q n) (A n))
    (X := dx (pureStep P) B) (Y := dy (pureStep P) (pureStep Q) B)
    t
    w h

structure Setting (D : Tiles) (i : Side) (a : Bool) (l : Filter ι) (p q r v : ι → Step)
    (P Q R : Turn) : Prop where
  hd : Patches D
  hp : Tendsto p l (𝓝 (pureStep P))
  hq : Tendsto q l (𝓝 (pureStep Q))
  hr : Tendsto r l (𝓝 (pureStep R))
  safe : ∀ᶠ n in l, Safe D i a (p n) (q n) (r n) (v n)
  unit : ∀ᶠ n in l, UnitStep (p n) ∧ UnitStep (q n) ∧ UnitStep (r n)
  pc : P.c = C
  ps : P.s = S
  vq : Q.Valid
  vr : R.Valid

theorem narrow {x : ℝ} (h : 0.05 ≤ x ∧ x ≤ 0.2) : InBox (C*x) (S*x) := by
  have lo : 0.999*x ≤ C*x := mul_le_mul_of_nonneg_right cLo.le (by linarith [h.1])
  have hi : C*x ≤ 1*x := mul_le_mul_of_nonneg_right cHi (by linarith [h.1])
  unfold InBox S; rcases h with ⟨hl,hh⟩; refine ⟨?_,?_,?_,?_⟩ <;> linarith

variable (s : Setting D i a l p q r v P Q R)
include s

theorem passF (rc : R.c = 0) (rs : R.s = 1) (ht : Target X Y)
    (he : inboxU (pureStep R) (lo (pureStep P) (pureStep Q) X Y)) :
    ∀ᶠ n in l, height (r n) (lo (p n) (q n) X Y) < 0 := by
  have hu : ∀ y, inboxU (pureStep R) (up (pureStep P) F y) := by
    intro y
    simpa [inboxU,across,up,Pt.X,Pt.Y,Pt.Z,pureStep,Step.c,Step.s,Step.x,Step.z,
      s.pc,s.ps,rc,rs] using narrow (x := F) (by norm_num [F])
  have hl : inboxU (pureStep R) (lo (pureStep P) (pureStep Q) F 0) := by
    simpa [lo,up,pureStep,Step.x,Step.z] using hu 0
  have hz : height (pureStep R) (up (pureStep P) F seed) < 0 := by
    norm_num [height,up,Pt.Y,Pt.Z,pureStep,Step.c,Step.s,Step.x,Step.z,rc,rs,seed]
  filter_upwards [s.safe,s.unit,uLim s.hr (upLim s.hp F seed) (hu _),
    uLim s.hr (upLim s.hp F 0) (hu _),uLim s.hr (loLim s.hp s.hq F tendsto_const_nhds) hl,
    uLim s.hr (loLim s.hp s.hq X tendsto_const_nhds) he,
    (zLim s.hr (upLim s.hp F seed)).eventually_lt_const hz] with n hn un a1 a2 a3 a4 a5
  exact fromF s.hd un.2.2 hn ht a1 a2 a3 a4 a5

theorem passE (qc : Q.c = 0) (qs : Q.s = 1)
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (ht : Target X Y)
    (he : inboxL (pureStep P) (pureStep Q) (sideUp (pureStep R) X Y)) :
    ∀ᶠ n in l, dh (p n) (q n) (sideUp (r n) (x n) (y n)) < 0 := by
  have hb : ∀ y, inboxL (pureStep P) (pureStep Q) (base (E i) y) := by
    intro y
    simpa [inboxL,dx,dy,dz,base,Pt.X,Pt.Y,Pt.Z,pureStep,Step.c,Step.s,Step.x,Step.z,
      s.pc,s.ps,qc,qs] using narrow (EBounds i)
  have hu : inboxL (pureStep P) (pureStep Q) (sideUp (pureStep R) (E i) 0) := by
    simpa [sideUp,base,pureStep,Step.x,Step.z] using hb 0
  have hz : dh (pureStep P) (pureStep Q) (base (E i) seed) < 0 := by
    norm_num [dh,base,Pt.Y,pureStep,Step.c,Step.s,Step.x,qc,qs,seed]
  filter_upwards [s.safe,s.unit,rectLim hx hy ht,
    lLim s.hp s.hq tendsto_const_nhds (hb seed),
    lLim s.hp s.hq tendsto_const_nhds (hb 0),
    lLim s.hp s.hq (sideLim s.hr tendsto_const_nhds tendsto_const_nhds) hu,
    lLim s.hp s.hq (sideLim s.hr hx hy) he,
    (dLim s.hp s.hq tendsto_const_nhds).eventually_lt_const hz] with n hn un ht' a1 a2 a3 a4 a5
  exact fromE s.hd un.1 un.2.1 hn ht' a1 a2 a3 a4 a5

end Prism.Endgame
