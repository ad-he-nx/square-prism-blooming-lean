module

public import Prism.DiskSquare

/-! The two halves of the model square and their common edge. -/
@[expose] public noncomputable section
namespace Prism.Disk
open Set Function

def width (b : Bool) (x : ℝ) : ℝ := if b then (1+x)/2 else (1-x)/2

def half (b : Bool) (x : A) : A := ⟨(width b x.val.1,x.val.2),
  ⟨by
    obtain ⟨a,c⟩ := x.property.1
    unfold width
    split <;> constructor <;> linarith,x.property.2⟩⟩

theorem half_cont (b : Bool) : Continuous (half b) := by
  cases b <;> unfold half width <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem half_inj (b : Bool) : Injective (half b) := by
  intro x y he
  have hx : width b x.val.1 = width b y.val.1 := congrArg (fun z : A => z.val.1) he
  apply Subtype.ext
  apply Prod.ext
  · unfold width at hx
    split at hx <;> linarith
  · have h := congrArg (fun z : A => z.val.2) he
    exact h

theorem halves_surj : Surjective (Sum.elim (half false) (half true)) := by
  intro p
  obtain ⟨a,c⟩ := p.property.1
  rcases le_total p.val.1 (1/2) with h|h
  · let x : A := ⟨(1-2*p.val.1,p.val.2),⟨by constructor <;> linarith,p.property.2⟩⟩
    refine ⟨Sum.inl x,Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1-(1-2*p.val.1))/2 = p.val.1
    ring
  · let x : A := ⟨(2*p.val.1-1,p.val.2),⟨by constructor <;> linarith,p.property.2⟩⟩
    refine ⟨Sum.inr x,Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1+(2*p.val.1-1))/2 = p.val.1
    ring

theorem halves_meet (x y : A) :
    half false x = half true y ↔ ∃ t : U, x = side t ∧ y = side t := by
  constructor
  · intro he
    have hw : (1-x.val.1)/2 = (1+y.val.1)/2 := congrArg (fun z : A => z.val.1) he
    have hy := congrArg (fun z : A => z.val.2) he
    change x.val.2 = y.val.2 at hy
    have hz : x.val.1 = 0 := by linarith only [hw,x.property.1.1,y.property.1.1]
    have hz' : y.val.1 = 0 := by linarith only [hw,hz]
    exact ⟨⟨x.val.2,x.property.2⟩,Subtype.ext (Prod.ext hz rfl),Subtype.ext (Prod.ext hz' hy.symm)⟩
  · rintro ⟨t,rfl,rfl⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ((1:ℝ)-0)/2 = (1+0)/2
    norm_num

def axis (x : A) := ∃ t : U, t.val ∈ Ioo (0:ℝ) 1 ∧ x = side t

theorem axis_iff (x : A) : axis x ↔ x.val.1 = 0 ∧ 0 < x.val.2 ∧ x.val.2 < 1 := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl,ht⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨x.val.2,x.property.2⟩,h',Subtype.ext (Prod.ext h rfl)⟩

theorem half_edge (b : Bool) (x : A) :
    (half b x).val ∈ frontier Sq ↔ x.val ∈ frontier Sq ∧ ¬axis x := by
  rw [on_edge,on_edge,axis_iff]
  obtain ⟨x0,x1⟩ := x.property.1
  obtain ⟨y0,y1⟩ := x.property.2
  cases b <;> simp only [half,width,Bool.false_eq_true,ite_true,ite_false] <;> grind

namespace Chart

variable {D B E F : Set X} {f : ℝ → X} (c : Chart D B f) (d : Chart E F f)

theorem mem (x : A) : c.map x ∈ D := by
  have sub : Set.range c.map ⊆ D := c.covers.subset
  exact sub ⟨x,rfl⟩

theorem meet (he : D ∩ E = f '' Icc 0 1) (x y : A) :
    c.map x = d.map y ↔ ∃ t : U, x = side t ∧ y = side t := by
  constructor
  · intro h
    have hm : c.map x ∈ D ∩ E := ⟨c.mem x,h.symm ▸ d.mem y⟩
    rw [he] at hm
    obtain ⟨t,ht,eq⟩ := hm
    let u : U := ⟨t,ht⟩
    refine ⟨u,c.inj ?_,d.inj ?_⟩
    · exact eq.symm.trans (c.seam u).symm
    · exact h.symm.trans (eq.symm.trans (d.seam u).symm)
  · rintro ⟨t,rfl,rfl⟩
    rw [c.seam,d.seam]

theorem on_seam (x : A) : c.map x ∈ f '' Ioo 0 1 ↔ axis x := by
  constructor
  · rintro ⟨t,ht,he⟩
    let u : U := ⟨t,ht.1.le,ht.2.le⟩
    exact ⟨u,ht,c.inj (he.symm.trans (c.seam u).symm)⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.val,ht,(c.seam t).symm⟩

end Chart
end Prism.Disk
