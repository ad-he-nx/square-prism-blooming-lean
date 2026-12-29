module

public import Prism.Frames

/-! Continuation of signed height across an uncut strip and along a panel.
Only interior points of the sheet are compared. -/
@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

variable {p q r v : Step} {D : Tiles} {i : Side} {a : Bool}
abbrev seed : ℝ := 1/1000000000000

theorem EBounds (i : Side) : 0.05 ≤ E i ∧ E i ≤ 0.2 := by
  unfold E; split <;> norm_num

theorem ray {x y b t : ℝ} (hb : 0.05 ≤ b ∧ b ≤ 0.2) (h : Target x y)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    0 < mix 0 y t ∧ mix 0 y t ≤ 0.018 ∧
    (|mix b x t - b| ≤ 0.005 ∨ InBox (mix b x t) (mix 0 y t)) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  have ht0 := ht.1
  have ht1 := ht.2
  have hp : 0 < y := by linarith
  have hl : 0 < mix 0 y t := by simpa [mix] using mul_pos ht0 hp
  have hr : mix 0 y t < 0.018 := by unfold mix; nlinarith
  refine ⟨hl,hr.le,?_⟩
  by_cases he : t ≤ 0.01
  · left; rw [abs_le]; unfold mix; constructor <;> nlinarith [hb.1,hb.2]
  right
  have hm := between (b := 0.221) (a := 0.039) (x := b) (y := x)
    (show t ∈ Icc (0:ℝ) 1 from ⟨ht0.le,ht1⟩) ⟨by linarith [hb.1],by linarith [hb.2]⟩ ⟨h1,h2⟩
  exact ⟨hm.1,hm.2,by unfold mix S; nlinarith,hr⟩

theorem uSign {A B : Pt} (hd : Patches D) (hr : UnitStep r)
    (ha : inboxU r A) (hb : inboxU r B)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ X Y, uAt D i (mate i) X Y →
      seg A B t ≠ sideUp r X Y)
    (h : height r A < 0) : height r B < 0 := by
  apply sign (by unfold height Pt.Z Pt.Y; fun_prop) h
  intro t ht hz
  obtain ⟨hx,hx',hy,hy'⟩ := boxU ha hb ht
  exact hn t ht _ _ (hd.coreU i _ _ hx.le hx'.le hy hy'.le) (upperInv hr hz)

theorem lSign {A B : Pt} (hd : Patches D) (hp : UnitStep p) (hq : UnitStep q)
    (ha : inboxL p q A) (hb : inboxL p q B)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ X Y, lAt D i X Y →
      seg A B t ≠ lo p q X Y)
    (h : dh p q A < 0) : dh p q B < 0 := by
  apply sign (by unfold dh dz Pt.Z Pt.X Pt.Y; fun_prop) h
  intro t ht hz
  obtain ⟨hx,hx',hy,hy'⟩ := boxL ha hb ht
  exact hn t ht _ _ (hd.coreL i _ _ hx.le hx'.le hy hy'.le) (lowerInv hp hq hz)

theorem fromF {x y : ℝ} (hd : Patches D) (hr : UnitStep r)
    (hs : Safe D i a p q r v)
    (h : Target x y)
    (h1 : inboxU r (up p F seed)) (h2 : inboxU r (up p F 0))
    (h3 : inboxU r (lo p q F 0)) (h4 : inboxU r (lo p q x y))
    (h5 : height r (up p F seed) < 0) : height r (lo p q x y) < 0 := by
  have ha : height r (up p F 0) < 0 := by
    refine uSign (i := i) hd hr h1 h2 ?_ h5
    intro t ht X Y hU
    have e : seg (up p F seed) (up p F 0) t = up p F ((1-t)*seed) := by
      simp only [seg,up,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]; constructor <;> try constructor
      all_goals ring
    rw [e]
    rcases ht.2.eq_or_lt with he|hl
    · rw [he,sub_self,zero_mul]
      simpa [seg,Pt.X,Pt.Y,Pt.Z] using hs.fu 0 X Y ⟨le_rfl,zero_le_one⟩ hU
    have hp : (1-t)*seed ∈ Ioc (0:ℝ) seed := by
      unfold seed; constructor <;> linarith [ht.1]
    exact hs.uu _ _ _ _ (hd.cylinder i _ hp.1 hp.2).2.2.1 hU
  have hb := uSign (i := i) hd hr h2 h3 (fun t ht X Y => hs.fu t X Y ht) ha
  refine uSign (i := i) hd hr h3 h4 ?_ hb
  intro t ht X Y hU
  rcases ht.1.eq_or_lt with he|hl
  · rw [← he]
    simpa [seg,Pt.X,Pt.Y,Pt.Z] using hs.fu 1 X Y ⟨zero_le_one,le_rfl⟩ hU
  have e : seg (lo p q F 0) (lo p q x y) t = lo p q (mix F x t) (mix 0 y t) := by
    simp only [seg,lo,mix,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]; constructor <;> try constructor
    all_goals ring
  rw [e]
  apply hs.lu _ _ _ _ _ hU
  obtain ⟨hy,hy',hx⟩ := ray (b := F) (by norm_num [F]) h (show t ∈ Ioc (0:ℝ) 1 from ⟨hl,ht.2⟩)
  rcases hx with hF|⟨a1,a2,a3,a4⟩
  · exact hd.leafF i _ _ hF hy hy'
  exact hd.coreL i _ _ a1.le a2.le a3 a4.le

theorem fromE {x y : ℝ} (hd : Patches D) (hp : UnitStep p) (hq : UnitStep q)
    (hs : Safe D i a p q r v)
    (h : Target x y)
    (h1 : inboxL p q (base (E i) seed)) (h2 : inboxL p q (base (E i) 0))
    (h3 : inboxL p q (sideUp r (E i) 0)) (h4 : inboxL p q (sideUp r x y))
    (h5 : dh p q (base (E i) seed) < 0) : dh p q (sideUp r x y) < 0 := by
  have ha : dh p q (base (E i) 0) < 0 := by
    refine lSign (i := i) hd hp hq h1 h2 ?_ h5
    intro t ht X Y hL
    have e : seg (base (E i) seed) (base (E i) 0) t = base (E i) ((1-t)*seed) := by
      simp only [seg,base,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]; constructor <;> try constructor
      all_goals ring
    rw [e]
    rcases ht.2.eq_or_lt with he|hl
    · rw [he,sub_self,zero_mul]
      simpa [seg,Pt.X,Pt.Y,Pt.Z] using hs.el 0 X Y ⟨le_rfl,zero_le_one⟩ hL
    have hp' : (1-t)*seed ∈ Ioc (0:ℝ) seed := by
      unfold seed; constructor <;> linarith [ht.1]
    exact (hs.lb _ _ _ _ hL (hd.cylinder i _ hp'.1 hp'.2).1).symm
  have hb := lSign (i := i) hd hp hq h2 h3 (fun t ht X Y => hs.el t X Y ht) ha
  refine lSign (i := i) hd hp hq h3 h4 ?_ hb
  intro t ht X Y hL
  rcases ht.1.eq_or_lt with he|hl
  · rw [← he]
    simpa [seg,Pt.X,Pt.Y,Pt.Z] using hs.el 1 X Y ⟨zero_le_one,le_rfl⟩ hL
  have e : seg (sideUp r (E i) 0) (sideUp r x y) t =
      sideUp r (mix (E i) x t) (mix 0 y t) := by
    simp only [seg,sideUp,mix,Pt.X,Pt.Y,Pt.Z,Prod.mk.injEq]; constructor <;> constructor <;> ring
  rw [e]; apply Ne.symm; apply hs.lu _ _ _ _ hL
  obtain ⟨hy,hy',hx⟩ := ray (EBounds i) h (show t ∈ Ioc (0:ℝ) 1 from ⟨hl,ht.2⟩)
  rcases hx with hE|⟨a1,a2,a3,a4⟩
  · exact hd.mateE i _ _ hE hy hy'
  exact hd.coreU i _ _ a1.le a2.le a3 a4.le

end Prism.Endgame
