module

public import Prism.OmaDefs
public import Prism.OmaFaces
public import Prism.OmaEdge
public import Prism.FoldChart

/-! The two lateral strips at a side occupy parts of the same original
facet. Their height coordinates have opposite orientations. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture Material Poly

def lateral (h : ℝ) (i : Side) : Set Space :=
  let c : ℝ := if i.1 then 1 else 0
  if i.2 then yFace h c else xFace h c

def facet (h : ℝ) : Plate → Set Space
  | .b | .l _ => zFace 0
  | .u _ => zFace h
  | .f i => lateral h i
  | .e i => lateral h (mate i)

theorem lateral_spec {h : ℝ} (hh : 0 < h) (i : Side) :
    IsExposed ℝ (body h) (lateral h i) ∧ Module.finrank ℝ (vectorSpan ℝ (lateral h i)) = 2 := by
  have he : (if i.1 then (1:ℝ) else 0) = 0 ∨ (if i.1 then (1:ℝ) else 0) = 1 := by
    split <;> simp
  rcases i with ⟨a,b⟩
  cases b
  · exact ⟨exposed_xFace he,dim_xFace hh (if a then 1 else 0)⟩
  · exact ⟨exposed_yFace he,dim_yFace hh (if a then 1 else 0)⟩

theorem facet_spec {h : ℝ} (hh : 0 < h) (p : Plate) :
    IsExposed ℝ (body h) (facet h p) ∧ Module.finrank ℝ (vectorSpan ℝ (facet h p)) = 2 := by
  cases p with
  | b | l _ => exact ⟨exposed_zFace hh (.inl rfl),dim_zFace _⟩
  | u _ => exact ⟨exposed_zFace hh (.inr rfl),dim_zFace _⟩
  | f i => exact lateral_spec hh i
  | e i => exact lateral_spec hh (mate i)

def wall (i : Side) (x d : ℝ) : Space := p3 ((G i x 0).1,(G i x 0).2,d)

theorem at_e (h : ℝ) (i : Side) (d y : ℝ) :
    foldedLabel h (.e i d y) = wall (mate i) y d := by
  simp [foldedLabel,wall,place,origin,initial,Plane.atXY,local3,Pt.X,Pt.Y,Pt.Z,swapG]

theorem at_f (h : ℝ) (i : Side) (x d : ℝ) :
    foldedLabel h (.f i x d) = wall i x (h-d) := by
  simp [foldedLabel,wall,place,origin,initial,Plane.atXY,local3,Pt.X,Pt.Y,Pt.Z,sub_eq_add_neg]

theorem at_l (h : ℝ) (i : Side) (x y : ℝ) :
    foldedLabel h (.l i x y) = p3 ((G i x y).1,(G i x y).2,0) := by
  simp [foldedLabel,place,origin,initial,Plane.atXY,local3,Pt.X,Pt.Y,Pt.Z]

theorem at_u (h : ℝ) (i : Side) (x y : ℝ) :
    foldedLabel h (.u i x y) = p3 ((G i x y).1,(G i x y).2,h) := by
  simp [foldedLabel,place,origin,initial,Plane.atXY,local3,Pt.X,Pt.Y,Pt.Z]

theorem on_lateral {h x d : ℝ} (i : Side) (hx : x ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) h) :
    wall i x d ∈ intrinsicInterior ℝ (lateral h i) := by
  have hy : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [lateral,wall,G,ite_true,Bool.false_eq_true,ite_false,sub_zero]
  · exact inside_block (inside_point _) (inside_range hx) (inside_range hd)
  · exact inside_block (inside_range hx) (inside_point _) (inside_range hd)
  · exact inside_block (inside_point _) (inside_range hy) (inside_range hd)
  · exact inside_block (inside_range hy) (inside_point _) (inside_range hd)

theorem wall_strict {h x d : ℝ} {F : Set Space} {i : Side}
    (hf : IsExposed ℝ (body h) F) (hr : Module.finrank ℝ (vectorSpan ℝ F) = 2)
    (hp : wall i x d ∈ intrinsicInterior ℝ F) (hd : d ∈ Icc (0:ℝ) h) :
    d ∈ Ioo (0:ℝ) h := by
  have hi : ((G i x 0).1 = 0 ∨ (G i x 0).1 = 1) ∨
      ((G i x 0).2 = 0 ∨ (G i x 0).2 = 1) := by
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> simp [G]
  have hn : ¬ (d = 0 ∨ d = h) := fun hz => no_horizontal_edge hf hr hp hz hi
  exact ⟨hd.1.lt_of_ne (by intro e; exact hn (.inl e.symm)),
    hd.2.lt_of_ne (by intro e; exact hn (.inr e))⟩

end Prism.Oma
