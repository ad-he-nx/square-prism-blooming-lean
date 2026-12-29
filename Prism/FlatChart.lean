module

public import Prism.OmaDefs

@[expose] public noncomputable section
namespace Prism.Oma
open Set Material OMA.S_wp_connellys_blooming_conjecture

theorem G_inv (i : Side) (x y : ℝ) : G i (G i x y).1 (G i x y).2 = (x,y) := by
  obtain ⟨a,b⟩ := i; cases a <;> cases b <;> simp [G]

def gHome (i : Side) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := fun x => G i x.1 x.2
  invFun := fun x => G i x.1 x.2
  left_inv := fun _ => G_inv _ _ _
  right_inv := fun _ => G_inv _ _ _
  continuous_toFun := by rcases i with ⟨a,b⟩; cases a <;> cases b <;> simp [G] <;> constructor <;> fun_prop
  continuous_invFun := by rcases i with ⟨a,b⟩; cases a <;> cases b <;> simp [G] <;> constructor <;> fun_prop

def flipAt (c : ℝ) : ℝ ≃ₜ ℝ where
  toFun := fun x => -c-x
  invFun := fun x => -c-x
  left_inv := by intro x; ring
  right_inv := by intro x; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def draw (h : ℝ) : Plate → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  | .b => Homeomorph.refl _
  | .u i => ((flipAt h).prodCongr (Homeomorph.refl ℝ)).trans (gHome i)
  | .l i => ((flipAt h).prodCongr (flipAt h)).trans (gHome i)
  | .e i => ((flipAt 0).prodCongr (Homeomorph.refl ℝ)).trans (gHome i)
  | .f i => ((flipAt h).prodCongr (flipAt 0)).trans (gHome i)

def toPaper (h : ℝ) (p : Plate) := (draw h p).trans p2.toHomeomorph

theorem paper_eq (h : ℝ) (p : Plate) (z : ℝ × ℝ) : toPaper h p z = paperAt h p z := by
  obtain ⟨x,y⟩ := z
  unfold paperAt flatLabel
  cases p with
  | b => rfl
  | u i => simp only [Plate.atXY]; rw [(show place _ _ = _ from (Flat.positions i x y h).1)]; rfl
  | l i => simp only [Plate.atXY]; rw [(show place _ _ = _ from (Flat.positions i x y h).2.1)]; rfl
  | e i =>
    change p2 (G i (-0-x) y) = p2 ((place (spread h) (.e i x y)).X,(place (spread h) (.e i x y)).Y)
    rw [(Flat.positions i x y h).2.2.1,neg_zero,zero_sub]; rfl
  | f i =>
    change p2 (G i (-h-x) (-0-y)) = p2 ((place (spread h) (.f i x y)).X,(place (spread h) (.f i x y)).Y)
    rw [(Flat.positions i x y h).2.2.2,neg_zero,zero_sub]; rfl

theorem paper_homeo (h : ℝ) (p : Plate) : ∃ e : (ℝ × ℝ) ≃ₜ Paper, ∀ z, e z = paperAt h p z :=
  ⟨toPaper h p,paper_eq h p⟩

theorem paper_cont (h : ℝ) (p : Plate) : Continuous (paperAt h p) := by
  rw [← funext (paper_eq h p)]; exact (toPaper h p).continuous

theorem patch_open (h : ℝ) (p : Plate) : IsOpen (patch h p) := by
  rw [patch,← funext (paper_eq h p),(toPaper h p).image_interior]; exact isOpen_interior

theorem patch_sub (h : ℝ) (p : Plate) : patch h p ⊆ interior (domain h) := by
  refine interior_maximal ?_ (patch_open h p)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,(show z ∈ region h p from interior_subset hz),rfl⟩

theorem flat_eval (h : ℝ) (a : Label) : flat (flatLabel h a) = p3 (place (spread h) a) := by
  change p3 ((place (spread h) a).X,(place (spread h) a).Y,0) = _
  rw [← Flat.planar h a]; rfl

theorem label_inj {h : ℝ} (hh : 0 < h) : InjOn (flatLabel h) (Prism.inside squareTiles h) := by
  intro a ha b hb he
  apply ends hh ha hb
  apply p3.injective; rw [← flat_eval,← flat_eval,he]

theorem label_exact {h : ℝ} (hh : 0 < h) {a b : Label} (ha : a ∈ sheet h) (hb : b ∈ sheet h) :
    flatLabel h a = flatLabel h b ↔ Glued h a b := by
  rw [← spread_exact hh ha hb]
  constructor
  · intro he; apply p3.injective; rw [← flat_eval,← flat_eval,he]
  intro he; unfold flatLabel; rw [he]

end Prism.Oma
