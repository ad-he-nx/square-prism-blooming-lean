module

public import Prism.Joint

/-! Recover the two nonwrapping turns from the unit directions of a
strip and its far plate, in the plane normal to their common hinge direction.
The excluded unit vector of each turn would fold two adjacent plates onto
one another. The other seam, at (-1,0), is crossed continuously. -/

@[expose] public noncomputable section
namespace Prism
open Set

abbrev Dir := ℝ × ℝ

structure DirectionOK (A B : Dir) : Prop where
  strip : A.1^2+A.2^2=1
  cap : B.1^2+B.2^2=1
  first : A ≠ (1,0)
  second : B ≠ (-A.1,-A.2)

namespace Direction

def encode (a : Dir) : Turn :=
  (if 0 ≤ a.2 then 1-a.1 else 3+a.1, a)

def far (a b : Dir) : Dir :=
  (-(a.1*b.1 + a.2*b.2), a.2*b.1 - a.1*b.2)

theorem far_unit {a b : Dir} (h : DirectionOK a b) :
    (far a b).1^2 + (far a b).2^2 = 1 := by
  simp only [far]
  linear_combination (b.1^2+b.2^2)*h.strip + h.cap

theorem far_clear {a b : Dir} (h : DirectionOK a b) : far a b ≠ (1,0) := by
  intro e
  have hh : -(a.1*b.1+a.2*b.2) = 1 := congrArg Prod.fst e
  have h0 : (a.1+b.1)^2+(a.2+b.2)^2=0 := by
    linear_combination h.strip + h.cap - 2*hh
  apply h.second
  apply Prod.ext
  · change b.1 = -a.1
    nlinarith only [h0,sq_nonneg (a.2+b.2)]
  · change b.2 = -a.2
    nlinarith only [h0,sq_nonneg (a.1+b.1)]

theorem cb {a : Dir} (h : a.1^2+a.2^2=1) (hn : a ≠ (1,0)) :
    -1 ≤ a.1 ∧ a.1 < 1 := by
  have le : -1 ≤ a.1 ∧ a.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.2]
  refine ⟨le.1,le.2.lt_of_ne ?_⟩
  intro e
  apply hn
  apply Prod.ext e
  change a.2 = 0
  rw [e] at h
  nlinarith

theorem spec {a : Dir} (h : a.1^2+a.2^2=1) (hn : a ≠ (1,0)) :
    (encode a).Valid ∧ (encode a).u ∈ Ioo (0:ℝ) 4 := by
  obtain ⟨lo,hi⟩ := cb h hn
  have e : a.1= -1 → a.2=0 := by intro hc; rw [hc] at h; nlinarith
  have p : (encode a).u ∈ Ioo (0:ℝ) 4 := by
    simp only [encode,Turn.u,mem_Ioo]
    split <;> constructor <;> linarith
  refine ⟨⟨Ioo_subset_Icc_self p,h,?_,?_⟩,p⟩
  · simp only [encode,Turn.u,Turn.c,Turn.s]
    split
    · exact fun _ => ⟨by ring,by assumption⟩
    · intro he
      have := e (by linarith)
      exact ⟨by linarith,by linarith⟩
  · simp only [encode,Turn.u,Turn.c,Turn.s]
    split
    · intro he
      have := e (by linarith)
      exact ⟨by linarith,by linarith⟩
    · exact fun _ => ⟨by ring,by linarith⟩

theorem encode_cont {α : Type*} [TopologicalSpace α] {a : α → Dir} (ha : Continuous a)
    (hu : ∀ t, (a t).1^2 + (a t).2^2 = 1) (hn : ∀ t, a t ≠ (1,0)) :
    Continuous (fun t => encode (a t)) := by
  unfold encode
  refine Continuous.prodMk ?_ ha
  refine Continuous.if_le (continuous_const.sub ha.fst) (continuous_const.add ha.fst)
    continuous_const ha.snd ?_
  intro t he
  have hx := (cb (hu t) (hn t)).2
  have hy := hu t
  rw [← he] at hy
  have hc : (a t).1 = -1 := by nlinarith
  linarith

end Direction

open Direction

/-- The second direction is taken relative to the ray pointing back along
the strip. For unit complex coordinates it equals −conj(A)·B. -/
def recover (A B : Dir) : Joint := (encode A,encode (far A B))

theorem recover_legal {A B : Dir} (h : DirectionOK A B) : (recover A B).Legal := by
  obtain ⟨va,pa⟩ := spec h.strip h.first
  obtain ⟨vb,pb⟩ := spec (far_unit h) (far_clear h)
  exact ⟨va,vb,pa,pb⟩

theorem recover_rotate {A B : Dir} (h : DirectionOK A B) : rotate (recover A B) = B := by
  apply Prod.ext <;> simp only [rotate,recover,encode,far,Turn.c,Turn.s]
  · linear_combination B.1 * h.strip
  · linear_combination B.2 * h.strip

theorem recover_fst {A B : Dir} (_h : DirectionOK A B) :
    (recover A B).1.c = A.1 ∧ (recover A B).1.s = A.2 := ⟨rfl,rfl⟩

theorem recover_continuous {A B : ℝ → Dir} {I : Set ℝ} (ha : ContinuousOn A I)
    (hb : ContinuousOn B I) (h : ∀ t ∈ I, DirectionOK (A t) (B t)) :
    ContinuousOn (fun t => recover (A t) (B t)) I := by
  rw [continuousOn_iff_continuous_domRestrict] at ha hb ⊢
  let a := I.domRestrict A
  let b := I.domRestrict B
  have ca : Continuous a := ha
  have cb : Continuous b := hb
  have ho : ∀ t, DirectionOK (a t) (b t) := fun t => h t t.property
  have cf : Continuous (fun t => far (a t) (b t)) := by unfold far;fun_prop
  exact (encode_cont ca (fun t => (ho t).strip) (fun t => (ho t).first)).prodMk
    (encode_cont cf (fun t => far_unit (ho t)) (fun t => far_clear (ho t)))

theorem recover_init : recover (0,1) (1,0) = ((1,0,1),(1,0,1)) := by
  norm_num [recover,encode,far]

theorem recover_final : recover (-1,0) (-1,0) = ((2,-1,0),(2,-1,0)) := by
  norm_num [recover,encode,far]

end Prism
