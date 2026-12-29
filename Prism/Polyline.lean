module

public import Prism.Seam
public import Prism.FoldTrace

/-!
Straight segment chains in the actual three-dimensional prism.
A continuous injective parametrization of their whole support is
constructed by joining consecutive pieces.
-/

@[expose] public noncomputable section
namespace Prism.Polyline
open Set Poly

def Arc (S : Set Pt) (a b : Pt) : Prop :=
  ∃ f : ℝ → Pt, Continuous f ∧ InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = S ∧ f 0 = a ∧ f 1 = b

theorem Arc.trans {S T : Set Pt} {a b c : Pt} (hs : Arc S a b) (ht : Arc T b c)
    (hj : ∀ p ∈ S, p ∈ T → p = b) : Arc (S ∪ T) a c := by
  obtain ⟨f,hf,hfi,rfl,h₀,h₁⟩ := hs
  obtain ⟨g,hg,hgi,rfl,h₂,h₃⟩ := ht
  let k := fun t : ℝ => if t ≤ 1/2 then f (2*t) else g (2*t-1)
  have hl (x : ℝ) (hx : x ≤ 1/2) : k x = f (2*x) := ite_eq_left hx
  have hr (x : ℝ) (hx : 1/2 ≤ x) : k x = g (2*x-1) := by
    rcases hx.eq_or_lt with rfl|hx
    · norm_num [k,h₁,h₂]
    exact ite_eq_right hx.not_ge
  have vl {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : x ≤ 1/2) : 2*x ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hx.1],by linarith⟩
  have vr {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : 1/2 ≤ x) : 2*x-1 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith,by linarith [hx.2]⟩
  have mixed {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
      (hx' : x ≤ 1/2) (hy' : 1/2 ≤ y) (he : k x = k y) : x = y := by
    rw [hl _ hx',hr _ hy'] at he
    have H := hj _ ⟨_,vl hx hx',rfl⟩ ⟨_,vr hy hy',he.symm⟩
    have H₁ := hfi (vl hx hx') (right_mem_Icc.mpr zero_le_one) (H.trans h₁.symm)
    have H₂ := hgi (vr hy hy') (left_mem_Icc.mpr zero_le_one) (he.symm.trans (H.trans h₂.symm))
    linarith
  refine ⟨k,?_,?_,?_,by norm_num [k,h₀],by norm_num [k,h₃]⟩
  · apply Continuous.if_le (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
      continuous_id continuous_const
    intro x hx
    change x = (1/2:ℝ) at hx
    norm_num [hx,h₁,h₂]
  · intro x hx y hy he
    rcases le_total x (1/2) with hx'|hx' <;> rcases le_total y (1/2) with hy'|hy'
    · rw [hl _ hx',hl _ hy'] at he
      linarith only [hfi (vl hx hx') (vl hy hy') he]
    · exact mixed hx hy hx' hy' he
    · exact (mixed hy hx hy' hx' he.symm).symm
    rw [hr _ hx',hr _ hy'] at he
    linarith only [hgi (vr hx hx') (vr hy hy') he]
  · ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases le_total x (1/2) with h|h
      · exact Or.inl ⟨_,vl hx h,(hl _ h).symm⟩
      exact Or.inr ⟨_,vr hx h,(hr _ h).symm⟩
    · rintro (⟨x,⟨h,h'⟩,rfl⟩|⟨y,⟨h,h'⟩,rfl⟩)
      · refine ⟨x/2,⟨by linarith,by linarith⟩,?_⟩
        rw [hl _ (by linarith),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      · refine ⟨(1+y)/2,⟨by linarith,by linarith⟩,?_⟩
        rw [hr _ (by linarith),show (2:ℝ)*((1+y)/2)-1=y by ring]

abbrev Node := Vertex × ℕ
abbrev Link := Node × Node

def xy (e : Link) : Segment := (e.1.1,e.2.1)
def xz (e : Link) : Segment := ((e.1.1.1,e.1.2),(e.2.1.1,e.2.2))
def yz (e : Link) : Segment := ((e.1.1.2,e.1.2),(e.2.1.2,e.2.2))

def loc (h : ℝ) (v : Node) : Pt := (val v.1.1,val v.1.2,h*val v.2)

def run (h : ℝ) (e : Link) (u : ℝ) : Pt :=
  ((interp (xy e) u).1,(interp (xy e) u).2,h*(interp (xz e) u).2)

def span (h : ℝ) (es : List Link) : Set Pt :=
  {p | ∃ e ∈ es, p ∈ run h e '' Icc 0 1}

def next2 (e f : Segment) : Bool := e.1 != e.2 && joinOK e f

def adjacent (e f : Link) : Bool :=
  e.2 == f.1 && (next2 (xy e) (xy f) || next2 (xz e) (xz f) || next2 (yz e) (yz f))

def distant (e f : Link) : Bool := apart (xy e) (xy f) || apart (xz e) (xz f)

def cert : List Link → Bool
  | [] => false
  | [e] => e.1 != e.2
  | e::f::fs => e.1 != e.2 && adjacent e f && fs.all (distant e) && cert (f::fs)

variable {h u v : ℝ} {e f : Link} {es : List Link} {p : Pt}

theorem run_zero (h : ℝ) (e : Link) : run h e 0 = loc h e.1 := by
  simp [run,loc,interp,xy,xz]

theorem run_one (h : ℝ) (e : Link) : run h e 1 = loc h e.2 := by
  simp [run,loc,interp,xy,xz]

private theorem projected (hh : 0 < h) (he : run h e u = run h f v) :
    interp (xy e) u = interp (xy f) v ∧ interp (xz e) u = interp (xz f) v ∧
    interp (yz e) u = interp (yz f) v := by
  obtain ⟨ha,hb,hc⟩ := (show _ ∧ _ ∧ _ from
    (by simpa only [run,Prod.mk.injEq] using he) :
    (interp (xy e) u).1 = (interp (xy f) v).1 ∧ (interp (xy e) u).2 = (interp (xy f) v).2 ∧
    h*(interp (xz e) u).2 = h*(interp (xz f) v).2)
  have hc' := mul_left_cancel₀ hh.ne' hc
  exact ⟨Prod.ext ha hb,Prod.ext ha hc',Prod.ext hb hc'⟩

theorem single (hh : 0 < h) (he : e.1 ≠ e.2) :
    Arc (run h e '' Icc 0 1) (loc h e.1) (loc h e.2) := by
  refine ⟨run h e,?_,?_,rfl,run_zero _ _,run_one _ _⟩
  · unfold run interp
    fun_prop
  · intro u _ v _ h'
    have hh' := projected hh h'
    by_cases hxy : (xy e).1 = (xy e).2
    · have hnx : (xz e).1 ≠ (xz e).2 := fun h'' => he (Prod.ext hxy (congrArg (fun u : Vertex => u.2) h''))
      exact interp_inj hnx hh'.2.1
    exact interp_inj hxy hh'.1

private theorem next2_point {s t : Segment} (h : next2 s t = true)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (he : interp s u = interp t v) : u = 1 := by
  simp only [next2,Bool.and_eq_true,bne_iff_ne] at h
  have H := (joinOnly h.2 (z := interp s u) ⟨u,hu.1,hu.2,rfl⟩ ⟨v,hv.1,hv.2,he⟩).2
  exact interp_inj h.1 (H.trans (blend_one (point s.1) (point s.2)).symm)

theorem one_joint (hh : 0 < h) (had : adjacent e f = true)
    (hp : p ∈ run h e '' Icc 0 1) (hp' : p ∈ run h f '' Icc 0 1) : p = loc h e.2 := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,he⟩ := hp'
  obtain ⟨a,b,c⟩ := projected hh he.symm
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true] at had
  have hu' : u = 1 := by
    rcases had.2 with (H|H)|H
    · exact next2_point H hu hv a
    · exact next2_point H hu hv b
    · exact next2_point H hu hv c
  rw [hu',run_one]

theorem no_joint (hh : 0 < h) (had : distant e f = true)
    (hp : p ∈ run h e '' Icc 0 1) (hp' : p ∈ run h f '' Icc 0 1) : False := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,he⟩ := hp'
  obtain ⟨a,b,_⟩ := projected hh he.symm
  simp only [distant,Bool.or_eq_true] at had
  rcases had with h'|h'
  · exact apart_disjoint h' (z := interp (xy e) u) ⟨u,hu.1,hu.2,rfl⟩ ⟨v,hv.1,hv.2,a⟩
  exact apart_disjoint h' (z := interp (xz e) u) ⟨u,hu.1,hu.2,rfl⟩ ⟨v,hv.1,hv.2,b⟩

theorem span_cons (h : ℝ) (e : Link) (es : List Link) :
    span h (e::es) = run h e '' Icc 0 1 ∪ span h es := by
  ext x
  simp [span]

theorem arc (hh : 0 < h) (hc : cert (e::es) = true) :
    Arc (span h (e::es)) (loc h e.1) (loc h ((e::es).getLast (by simp)).2) := by
  induction es generalizing e with
  | nil =>
    simp only [cert,bne_iff_ne] at hc
    have H : span h [e] = run h e '' Icc 0 1 := by ext x; simp [span]
    rw [H]
    exact single hh hc
  | cons f fs ih =>
    rw [cert] at hc
    simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at hc
    obtain ⟨⟨⟨he,hj⟩,hd⟩,hc⟩ := hc
    have heq : e.2 = f.1 := by
      simp only [adjacent,Bool.and_eq_true,beq_iff_eq] at hj
      exact hj.1
    have h' := ih hc
    rw [← heq] at h'
    rw [span_cons,List.getLast_cons_cons]
    refine (single hh he).trans h' ?_
    rintro x hx ⟨g,hg,hx'⟩
    rcases List.mem_cons.mp hg with rfl|hg'
    · exact one_joint hh hj hx hx'
    exact (no_joint hh (hd g hg') hx hx').elim

end Prism.Polyline
