module

public import Prism.ForcingCore

/-! Orthogonal coordinates on the two plates at the last comparison. -/
@[expose] public noncomputable section
namespace Prism.Endgame
open Set Filter Topology AngleTest

def dx (p : Step) (T : Pt) : ℝ := p.c*(T.X-p.x)+p.s*(T.Z-p.z)
def dz (p q : Step) (T : Pt) : ℝ := p.s*(T.X-p.x)-p.c*(T.Z-p.z)-q.z
def dy (p q : Step) (T : Pt) : ℝ := q.c*(T.Y-q.x)+q.s*dz p q T
def dh (p q : Step) (T : Pt) : ℝ := q.c*dz p q T-q.s*(T.Y-q.x)
def normal (p q r : Step) : ℝ := q.s*r.s-p.c*q.c*r.c

abbrev UnitStep (p : Step) := p.c^2+p.s^2=1

variable {p q r v : Step} {T : Pt}

theorem upperInv (hr : UnitStep r) (hz : height r T = 0) :
    T = sideUp r T.X (across r T) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change T.Y = r.c * across r T + r.x
    unfold across; unfold height at hz; unfold UnitStep at hr
    linear_combination -(T.Y-r.x)*hr - r.s*hz
  · change T.Z = r.s * across r T + r.z
    unfold across; unfold height at hz; unfold UnitStep at hr
    linear_combination -(T.Z-r.z)*hr + r.c*hz

theorem lowerInv (hp : UnitStep p) (hq : UnitStep q) (hz : dh p q T = 0) :
    T = lo p q (dx p T) (dy p q T) := by
  unfold UnitStep at hp hq
  unfold dh at hz
  have he : q.s*dy p q T = dz p q T := by
    unfold dy
    linear_combination dz p q T * hq - q.c * hz
  apply Prod.ext
  · change T.X = p.c*dx p T + p.s*(q.s*dy p q T+q.z)+p.x
    rw [he]; unfold dx dz
    linear_combination -(T.X-p.x)*hp
  apply Prod.ext
  · change T.Y = q.c*dy p q T + q.x
    unfold dy
    linear_combination -(T.Y-q.x)*hq - q.s*hz
  · change T.Z = p.s*dx p T - p.c*(q.s*dy p q T+q.z)+p.z
    rw [he]; unfold dx dz
    linear_combination -(T.Z-p.z)*hp

theorem transfer (hp : UnitStep p) (hr : UnitStep r) (x y : ℝ) :
    dh p q (sideUp r (lo p q x y).X (across r (lo p q x y))) =
      -height r (lo p q x y) * normal p q r := by
  have h1 : ∀ A : Pt, dh p q (sideUp r A.X (across r A)) =
      dh p q A - height r A * normal p q r := by
    intro A
    simp only [dh, dz, sideUp, across, height, normal, Pt.X, Pt.Y, Pt.Z]
    unfold UnitStep at hr
    linear_combination (-q.s*(A.2.1-r.x)-q.c*p.c*(A.2.2-r.z))*hr
  rw [h1]
  have h2 : dh p q (lo p q x y) = 0 := by
    simp only [dh, dz, lo, Pt.X, Pt.Y, Pt.Z]
    unfold UnitStep at hp
    linear_combination q.c*(q.s*y+q.z)*hp
  rw [h2,zero_sub,neg_mul]

def InBox (x y : ℝ) : Prop :=
  0.039 < x ∧ x < 0.221 ∧ 0.037*S^2 < y ∧ y < 0.018

def Target (x y : ℝ) : Prop :=
  0.039 < x ∧ x < 0.221 ∧ 0.000000001 < y ∧ y < 0.018

theorem target_in {x y : ℝ} (h : Target x y) : InBox x y :=
  ⟨h.1,h.2.1,lt_trans (by norm_num [S]) h.2.2.1,h.2.2.2⟩

def inboxU (r : Step) (T : Pt) : Prop := InBox T.X (across r T)
def inboxL (p q : Step) (T : Pt) : Prop := InBox (dx p T) (dy p q T)

def mix (x y u : ℝ) : ℝ := (1-u)*x+u*y

theorem between {a b x y u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) : mix x y u ∈ Ioo a b := by
  rcases le_total x y with h|h
  · exact ⟨hx.1.trans_le (by unfold mix; nlinarith [hu.1]),
      lt_of_le_of_lt (by unfold mix; nlinarith [hu.2]) hy.2⟩
  · exact ⟨hy.1.trans_le (by unfold mix; nlinarith [hu.2]),
      lt_of_le_of_lt (by unfold mix; nlinarith [hu.1]) hx.2⟩

theorem InBox.interp {x y x' y' u : ℝ} (h : InBox x y)
    (h' : InBox x' y') (hu : u ∈ Icc (0:ℝ) 1) :
    InBox (mix x x' u) (mix y y' u) := by
  have h1 := between hu (show x ∈ Ioo 0.039 0.221 from ⟨h.1,h.2.1⟩) ⟨h'.1,h'.2.1⟩
  have h2 := between hu (show y ∈ Ioo (0.037*S^2) 0.018 from h.2.2) h'.2.2
  exact ⟨h1.1,h1.2,h2⟩

theorem boxU {A B : Pt} {t : ℝ} (ha : inboxU r A) (hb : inboxU r B)
    (ht : t ∈ Icc (0:ℝ) 1) : inboxU r (seg A B t) := by
  have e : across r (seg A B t) = mix (across r A) (across r B) t := by
    simp only [across,seg,mix,Pt.Y,Pt.Z]; ring
  unfold inboxU; rw [e]; exact InBox.interp ha hb ht

theorem boxL {A B : Pt} {t : ℝ} (ha : inboxL p q A) (hb : inboxL p q B)
    (ht : t ∈ Icc (0:ℝ) 1) : inboxL p q (seg A B t) := by
  have e1 : dx p (seg A B t) = mix (dx p A) (dx p B) t := by
    simp only [dx,seg,mix,Pt.X,Pt.Z]; ring
  have e2 : dy p q (seg A B t) = mix (dy p q A) (dy p q B) t := by
    simp only [dy,dz,seg,mix,Pt.X,Pt.Y,Pt.Z]; ring
  unfold inboxL; rw [e1,e2]; exact InBox.interp ha hb ht

theorem sign {A B : Pt} {f : Pt → ℝ} (hf : Continuous f) (h0 : f A < 0)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, f (seg A B t) ≠ 0) : f B < 0 := by
  by_contra! h
  have hc : Continuous (fun t => f (seg A B t)) := hf.comp (by unfold seg; fun_prop)
  have he : (0:ℝ) ∈ Icc (f (seg A B 0)) (f (seg A B 1)) := by
    simpa [seg,Pt.X,Pt.Y,Pt.Z] using And.intro h0.le h
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one hc.continuousOn he
  exact hn t ht heq

end Prism.Endgame
