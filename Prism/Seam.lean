module

public import Prism.EarSeparate

/-!
The relative interior of the attaching edge must avoid the rest
of the old boundary. The checker uses projections onto coordinate
axes or onto normals to one of the tested segments.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

def ahead (a b c d : ℤ) : Bool :=
  max c d ≤ a && max c d ≤ b && max c d < max a b

def apartOpen (a b c d : ℤ) : Bool := ahead a b c d || ahead (-a) (-b) (-c) (-d)

def seamClear (e f : Segment) : Bool :=
  apartOpen e.1.1 e.2.1 f.1.1 f.2.1 || apartOpen e.1.2 e.2.2 f.1.2 f.2.2 ||
  apartOpen (det f e.1) (det f e.2) 0 0 || apartOpen 0 0 (det e f.1) (det e f.2)

variable {a b c d : ℤ} {s t : ℝ} {e f : Segment}

private theorem mix_ahead (h : ahead a b c d = true)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*(c:ℝ)+t*d < (1-s)*(a:ℝ)+s*b := by
  simp only [ahead,Bool.and_eq_true,decide_eq_true_eq,lt_max_iff] at h
  let m := ((max c d:ℤ):ℝ)
  have hc : (c:ℝ) ≤ m := by unfold m; exact_mod_cast le_max_left c d
  have hd : (d:ℝ) ≤ m := by unfold m; exact_mod_cast le_max_right c d
  have hu : (1-t)*(c:ℝ)+t*d ≤ m := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hd ht.1]
  apply hu.trans_lt
  rcases h with ⟨⟨ha,hb⟩,ha'|hb'⟩
  · have hh : m < a := by unfold m; exact_mod_cast ha'
    have hh' : m ≤ b := by unfold m; exact_mod_cast hb
    linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr hs.2),mul_le_mul_of_nonneg_left hh' hs.1.le]
  · have hh : m ≤ a := by unfold m; exact_mod_cast ha
    have hh' : m < b := by unfold m; exact_mod_cast hb'
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs.2.le),mul_lt_mul_of_pos_left hh' hs.1]

private theorem mix_apart {k : ℝ} (hk : k ≠ 0) (h : apartOpen a b c d = true)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-s)*((a:ℝ)/k)+s*((b:ℝ)/k) ≠ (1-t)*((c:ℝ)/k)+t*((d:ℝ)/k) := by
  intro hh
  field_simp at hh
  simp only [apartOpen,Bool.or_eq_true] at h
  rcases h with h|h
  · linarith only [mix_ahead h hs ht,hh]
  · have H := mix_ahead h hs ht
    push_cast at H
    linarith only [H,hh]

theorem seam_free (h : seamClear e f = true)
    (hs : s ∈ Ioo (0:ℝ) 1) : ¬onEdge f (interp e s) := by
  intro hm
  obtain ⟨t,ht,ht',he⟩ := hm
  change interp e s = interp f t at he
  have hk : (scale:ℝ) ≠ 0 := by unfold scale; positivity
  have ht'' : t ∈ Icc (0:ℝ) 1 := ⟨ht,ht'⟩
  simp only [seamClear,Bool.or_eq_true] at h
  rcases h with ((hx|hy)|hx)|hy
  · have H := mix_apart hk hx hs ht''
    push_cast at H
    exact H (congrArg Prod.fst he)
  · have H := mix_apart hk hy hs ht''
    push_cast at H
    exact H (congrArg Prod.snd he)
  · have H := mix_apart (pow_ne_zero 2 hk) hx hs ht''
    have h' := congrArg (side f) he
    change side f (blend (point e.1) (point e.2) s) =
      side f (blend (point f.1) (point f.2) t) at h'
    rw [blend_side,blend_side,on_zero (left_end f),on_zero (right_end f),det_real,det_real] at h'
    apply H
    simpa using h'
  · have H := mix_apart (pow_ne_zero 2 hk) hy hs ht''
    have h' := congrArg (side e) he
    change side e (blend (point e.1) (point e.2) s) =
      side e (blend (point f.1) (point f.2) t) at h'
    rw [blend_side,blend_side,on_zero (left_end e),on_zero (right_end e),det_real,det_real] at h'
    apply H
    simpa using h'

theorem interp_image (e : Segment) : interp e '' Icc 0 1 = {w | onEdge e w} := by
  ext w
  constructor
  · rintro ⟨u,⟨h,k⟩,rfl⟩
    exact ⟨u,h,k,rfl⟩
  · rintro ⟨u,h,k,rfl⟩
    exact ⟨u,⟨h,k⟩,rfl⟩

theorem interp_inj (h : e.1 ≠ e.2) : Function.Injective (interp e) := by
  intro u v huv
  by_contra h'
  apply h
  apply point_inj
  have H := congrArg Prod.fst huv
  have H' := congrArg Prod.snd huv
  simp only [interp] at H H'
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u-v)*(val e.1.1-val e.2.1) = 0 by linarith only [H])).resolve_left
    exact sub_ne_zero.mpr h'
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u-v)*(val e.1.2-val e.2.2) = 0 by linarith only [H'])).resolve_left
    exact sub_ne_zero.mpr h'

namespace Ear

variable {t : Ear} {es : List Segment}

theorem first_clear (ht : t.positive = true) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ¬onEdge t.first (interp t.base u) ∧ ¬onEdge t.last (interp t.base u) := by
  have H : interp t.base u = t.mix (1-u) 0 u := by simp [mix,interp,base]
  have h : (1-u)+0+u=1 := by ring
  rw [H]
  constructor
  · intro hm
    have hh := on_zero hm
    rw [mix_first _ h] at hh
    exact (mul_pos hu.1 (area_pos ht)).ne' hh
  · intro hm
    have hh := on_zero hm
    rw [mix_last _ h] at hh
    exact (mul_pos (sub_pos.mpr hu.2) (area_pos ht)).ne' hh

theorem boundary_step (ht : t.positive = true)
    (hs : es.all (seamClear t.base) = true) :
    (edgeSet (t.base::es) ∪ edgeSet (edgeList t.polygon)) \ interp t.base '' Ioo 0 1 =
        edgeSet (t.first :: t.last :: es) := by
  ext z
  simp only [Set.mem_sdiff,Set.mem_union,edges,edgeSet_cons]
  have hbase (h : onEdge t.base z) (hh : z ∉ interp t.base '' Ioo 0 1) :
      onEdge t.first z ∨ onEdge t.last z ∨ z ∈ edgeSet es := by
    obtain ⟨u,hu,hu',he'⟩ := h
    change z = interp t.base u at he'
    subst z
    rcases hu.eq_or_lt with h₀|h₀
    · subst u
      rw [show interp t.base 0 = point t.a from blend_zero (point t.a) (point t.c)]
      exact Or.inl (left_end _)
    rcases hu'.eq_or_lt with h₁|h₁
    · subst u
      rw [show interp t.base 1 = point t.c from blend_one (point t.a) (point t.c)]
      exact Or.inr (Or.inl (right_end _))
    exact (hh ⟨u,⟨h₀,h₁⟩,rfl⟩).elim
  constructor
  · rintro ⟨(h|h)|(h|h|h),hh⟩
    · exact hbase h hh
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact hbase h hh
  · intro h
    constructor
    · rcases h with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr h)
    · rintro ⟨u,hu,rfl⟩
      rcases h with h|h|⟨g,hg,h⟩
      · exact (first_clear ht hu).1 h
      · exact (first_clear ht hu).2 h
      · exact seam_free (List.all_eq_true.mp hs g hg) hu h

end Ear
end Prism.Poly
