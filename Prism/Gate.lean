module

public import Prism.Interior
public import Prism.Disk

/-! The hinge tree. Each non-root plate is attached along one edge.
Cutting any such tree edge separates a branch tail from the rest. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material

inductive Gate where
  | be (i : Side)
  | eu (i : Side)
  | uf (i : Side)
  | fl (i : Side)

namespace Gate

def above : Gate → Plate
  | .be i => .e i
  | .eu i => .u i
  | .uf i => .f i
  | .fl i => .l i

def below : Gate → Plate
  | .be _ => .b
  | .eu i => .e i
  | .uf i => .u i
  | .fl i => .f i

def inTail : Gate → Plate → Prop
  | .be i,.e j | .be i,.u j | .be i,.f j | .be i,.l j
  | .eu i,.u j | .eu i,.f j | .eu i,.l j
  | .uf i,.f j | .uf i,.l j | .fl i,.l j => i = j
  | _,_ => False

def lo : Gate → ℝ
  | .be i | .eu i => leftE (mate i)
  | .uf i | .fl i => leftF i

def hi : Gate → ℝ
  | .be i | .eu i => rightE (mate i)
  | .uf i | .fl i => rightF i

def label (h : ℝ) : Gate → ℝ → Label
  | .be i,t => .e i 0 t
  | .eu i,t => .e i h t
  | .uf i,t => .f i t 0
  | .fl i,t => .f i t h

def cap (_h : ℝ) : Gate → ℝ → Label
  | .be i,t => .b (G i 0 t).1 (G i 0 t).2
  | .eu i,t => .u i 0 t
  | .uf i,t => .u i t 0
  | .fl i,t => .l i t 0

def pos (g : Gate) (h t : ℝ) : plane := xy h (label h g t)
def bank (g : Gate) (h : ℝ) := g.pos h '' Icc g.lo g.hi
def middle (g : Gate) (h : ℝ) := g.pos h '' Ioo g.lo g.hi

theorem order (g : Gate) : g.lo < g.hi := by
  cases g with
  | be i | eu i => exact (endsE (mate i)).1
  | uf i | fl i => exact (endsF i).1

theorem above_mem (g : Gate) : g.inTail g.above := by cases g <;> rfl
theorem below_out (g : Gate) : ¬ g.inTail g.below := by cases g <;> exact id

theorem cut (g k : Gate) (hn : k ≠ g) : g.inTail k.above ↔ g.inTail k.below := by
  cases g <;> cases k <;> simp [inTail,above,below] at * <;> exact Ne.symm hn

variable {g k : Gate} {h t : ℝ}

theorem glued (h : ℝ) (ht : t ∈ Icc g.lo g.hi) :
    Glued h (label h g t) (cap h g t) := by
  cases g with
  | be i => exact .be i t ((endsE _).2.1 _ |>.mp ht)
  | eu i => exact .eu i t ((endsE _).2.1 _ |>.mp ht)
  | uf i => exact .uf i t ((endsF _).2.1 _ |>.mp ht)
  | fl i => exact .fl i t ((endsF _).2.1 _ |>.mp ht)

theorem member (hh : 0 < h) (ht : t ∈ Ioo g.lo g.hi) : label h g t ∈ Prism.inside squareTiles h := by
  cases g with
  | be i => exact ⟨⟨le_rfl,hh.le⟩,(endsE _).2.2 _ |>.mp ht⟩
  | eu i => exact ⟨⟨hh.le,le_rfl⟩,(endsE _).2.2 _ |>.mp ht⟩
  | uf i => exact ⟨(endsF _).2.2 _ |>.mp ht,le_rfl,hh.le⟩
  | fl i => exact ⟨(endsF _).2.2 _ |>.mp ht,hh.le,le_rfl⟩

theorem contacts (hh : 0 < h) (ht : t ∈ Icc g.lo g.hi) :
    g.pos h t ∈ tile h g.below ∧ g.pos h t ∈ tile h g.above := by
  have he : g.pos h t = xy h (cap h g t) := xy_glued _ (glued h ht)
  cases g with
  | be i =>
    obtain ⟨a,_,b,_⟩ := attachedE (i := i) hh ((endsE _).2.1 _ |>.mp ht)
    exact ⟨he.symm ▸ (show xy h (cap h (.be i) t) ∈ tile h .b from xy_tile b),xy_tile a⟩
  | eu i =>
    obtain ⟨_,a,_,b⟩ := attachedE (i := i) hh ((endsE _).2.1 _ |>.mp ht)
    exact ⟨xy_tile a,he.symm ▸ (show xy h (cap h (.eu i) t) ∈ tile h (.u i) from xy_tile b)⟩
  | uf i =>
    obtain ⟨a,_,b,_⟩ := attachedF (i := i) hh ((endsF _).2.1 _ |>.mp ht)
    exact ⟨he.symm ▸ (show xy h (cap h (.uf i) t) ∈ tile h (.u i) from xy_tile b),xy_tile a⟩
  | fl i =>
    obtain ⟨_,a,_,b⟩ := attachedF (i := i) hh ((endsF _).2.1 _ |>.mp ht)
    exact ⟨xy_tile a,he.symm ▸ (show xy h (cap h (.fl i) t) ∈ tile h (.l i) from xy_tile b)⟩

theorem pos_cont (g : Gate) (h : ℝ) : Continuous (g.pos h) := by
  cases g with
  | be i =>
    exact (draw h (.e i)).continuous.comp
      (show Continuous (fun t : ℝ => ((0:ℝ),t)) from continuous_const.prodMk continuous_id) |>.congr
        (fun t => (xy_at h (.e i) (0,t)).symm)
  | eu i =>
    exact (draw h (.e i)).continuous.comp
      (show Continuous (fun t : ℝ => (h,t)) from continuous_const.prodMk continuous_id) |>.congr
        (fun t => (xy_at h (.e i) (h,t)).symm)
  | uf i =>
    exact (draw h (.f i)).continuous.comp
      (show Continuous (fun t : ℝ => (t,(0:ℝ))) from continuous_id.prodMk continuous_const) |>.congr
        (fun t => (xy_at h (.f i) (t,0)).symm)
  | fl i =>
    exact (draw h (.f i)).continuous.comp
      (show Continuous (fun t : ℝ => (t,h)) from continuous_id.prodMk continuous_const) |>.congr
        (fun t => (xy_at h (.f i) (t,h)).symm)

end Gate
end Prism.Oma
