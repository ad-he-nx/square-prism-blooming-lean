module

public import Prism.Seam

/-!
A finite shell is stored in reverse attachment order. At each step
one boundary edge is replaced by the two other sides of an ear.
The verifier checks both the exact attachment and boundary bookkeeping.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology

def DiskJoin : Prop := ∀ {D B E F : Set plane}, IsDisk D B → IsDisk E F →
    ∀ {f : ℝ → plane}, ContinuousOn f (Icc 0 1) → InjOn f (Icc 0 1) →
    D ∩ E = f '' Icc 0 1 → f '' Icc 0 1 ⊆ B → f '' Icc 0 1 ⊆ F →
    IsDisk (D ∪ E) ((B ∪ F) \ f '' Ioo 0 1)

namespace Ear

def outline : List Ear → List Segment
  | [] => []
  | t::ts => if ts.isEmpty then edgeList t.polygon
             else t.first :: t.last :: (outline ts).erase t.base

def join (t : Ear) (ts : List Ear) : Bool :=
  (outline ts).contains t.base && ts.all (separate t) &&
  ((outline ts).erase t.base).all (seamClear t.base)

def shell : List Ear → Bool
  | [] => false
  | t::ts => t.positive && (ts.isEmpty || (join t ts && shell ts))

def cert (p : Polygon) (ts : List Ear) : Bool :=
  shell ts && decide ((outline ts).Perm (edgeList p))

def cover (ts : List Ear) : Set plane := {z | ∃ t ∈ ts, z ∈ t.hull}

theorem cover_cons (t : Ear) (ts : List Ear) : cover (t::ts) = cover ts ∪ t.hull := by
  ext w
  simp [cover,or_comm]

theorem cover_one (t : Ear) : cover [t] = t.hull := by
  ext w
  simp [cover]

variable {ts : List Ear} {t : Ear} {es : List Segment} {z : plane}

theorem cover_sub {D B : Set plane} (h : IsDisk D B) : B ⊆ D := by
  obtain ⟨e,he⟩ := h
  rw [← he]
  exact fun _ ⟨x,_,hx⟩ => hx ▸ (e x).property

theorem join_contact (hd : IsDisk (cover ts) (edgeSet (outline ts)))
    (ht : t.positive = true) (hj : t.join ts = true) :
    cover ts ∩ t.hull = interp t.base '' Icc 0 1 := by
  simp only [join,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at hj
  rw [interp_image]
  ext w
  constructor
  · rintro ⟨⟨r,hr,hr'⟩,hw⟩
    exact separate_contact ht (hj.1.2 r hr) hw hr'
  · intro h
    exact ⟨cover_sub hd ⟨t.base,hj.1.1,h⟩,
      cover_sub (disk ht) ((edges _ _).mpr (Or.inr (Or.inr h)))⟩

theorem join_disk (glue : DiskJoin) (hd : IsDisk (cover ts) (edgeSet (outline ts)))
    (ht : t.positive = true) (hj : t.join ts = true) (hn : ts.isEmpty = false) :
    IsDisk (cover (t::ts)) (edgeSet (outline (t::ts))) := by
  have hc := join_contact hd ht hj
  simp only [join,Bool.and_eq_true,List.contains_iff_mem] at hj
  have hb : interp t.base '' Icc 0 1 ⊆ edgeSet (outline ts) := by
    rw [interp_image]
    exact fun _ h => ⟨_,hj.1.1,h⟩
  have hf : interp t.base '' Icc 0 1 ⊆ edgeSet (edgeList t.polygon) := by
    rw [interp_image]
    exact fun w h => (edges _ w).mpr (Or.inr (Or.inr h))
  have hg := glue hd (disk ht) (interp_cont t.base).continuousOn
    (interp_inj (e := t.base) (base_ne ht)).injOn hc hb hf
  rw [edgeSet_perm (List.perm_cons_erase hj.1.1),boundary_step ht hj.2] at hg
  rw [cover_cons,outline,hn]
  exact hg

theorem shell_disk (glue : DiskJoin) (h : shell ts = true) :
    IsDisk (cover ts) (edgeSet (outline ts)) := by
  induction ts with
  | nil => simp [shell] at h
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [shell,List.isEmpty,Bool.true_or,Bool.and_true] at h
      rw [cover_one]
      exact disk h
    | cons r rs =>
      rw [shell] at h
      simp only [List.isEmpty,Bool.false_or,Bool.and_eq_true] at h
      exact join_disk glue (ih h.2.2) h.1 h.2.1 rfl

theorem shell_positive (h : shell ts = true) : ∀ t ∈ ts, t.positive = true := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [shell] at h
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact h.1
    rcases h.2 with he|hs
    · simp [List.isEmpty_iff.mp he] at hr
    exact ih hs.2 _ hr

end Ear
end Prism.Poly
