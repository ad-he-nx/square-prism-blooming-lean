module

public import Prism.LayoutXY
public import Prism.OmaWall
public import Prism.MaterialPlane

/-! Explicit affine charts, both for the planar development and for the
folding on each plate. The planar chart inverses are affine as well. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material OMA.S_wp_connellys_blooming_conjecture

namespace Aff

abbrev X : plane →ᵃ[ℝ] ℝ := AffineMap.fst
abbrev Y : plane →ᵃ[ℝ] ℝ := AffineMap.snd
abbrev K (r : ℝ) : plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ plane r

def orient (i : Side) : plane →ᵃ[ℝ] plane :=
  if i.1 then
    if i.2 then (K 1 - X).prod (K 1 - Y) else (K 1 - Y).prod (K 1 - X)
  else if i.2 then X.prod Y else Y.prod X

theorem orient_apply (i : Side) (z : plane) : orient i z = G i z.1 z.2 := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem orient_home (i : Side) : ⇑(gHome i) = ⇑(orient i) :=
  funext fun z => (orient_apply i z).symm

def reflect (h : ℝ) : Plate → plane →ᵃ[ℝ] plane
  | .b => X.prod Y
  | .u _ => (K (-h) - X).prod Y
  | .l _ => (K (-h) - X).prod (K (-h) - Y)
  | .e _ => (K (-0) - X).prod Y
  | .f _ => (K (-h) - X).prod (K (-0) - Y)

def drawing (h : ℝ) (p : Plate) : plane →ᵃ[ℝ] plane :=
  (orient p.side).comp (reflect h p)

def inverse (h : ℝ) (p : Plate) : plane →ᵃ[ℝ] plane :=
  (reflect h p).comp (orient p.side)

theorem drawing_eq (h : ℝ) (p : Plate) (z : plane) : drawing h p z = draw h p z := by
  rw [drawing,AffineMap.comp_apply,orient_apply]
  cases p <;> rfl

theorem inverse_eq (h : ℝ) (p : Plate) (z : plane) : inverse h p z = (draw h p).symm z := by
  rw [inverse,AffineMap.comp_apply,orient_apply]
  cases p <;> rfl

def chart (h : ℝ) (p : Plate) : plane →ᵃ[ℝ] Paper :=
  p2.toLinearEquiv.toAffineEquiv.toAffineMap.comp (drawing h p)

def back (h : ℝ) (p : Plate) : Paper →ᵃ[ℝ] plane :=
  (inverse h p).comp p2.symm.toLinearEquiv.toAffineEquiv.toAffineMap

theorem chart_eq (h : ℝ) (p : Plate) : ⇑(toPaper h p) = ⇑(chart h p) := by
  funext z
  exact congrArg p2 (drawing_eq h p z).symm

theorem back_eq (h : ℝ) (p : Plate) (z : Paper) : back h p z = (toPaper h p).symm z :=
  inverse_eq h p (p2.symm z)

def withHeight (a : plane →ᵃ[ℝ] plane) (b : plane →ᵃ[ℝ] ℝ) : plane →ᵃ[ℝ] Pt :=
  (X.comp a).prod ((Y.comp a).prod b)

def position (h : ℝ) : Plate → plane →ᵃ[ℝ] Pt
  | .b => withHeight (X.prod Y) (K 0)
  | .u i => withHeight (orient i) (K h)
  | .l i => withHeight (orient i) (K 0)
  | .e i => withHeight ((orient (mate i)).comp (Y.prod (K 0))) X
  | .f i => withHeight ((orient i).comp (X.prod (K 0))) (K h - Y)

theorem position_eq (h : ℝ) (p : Plate) (z : plane) :
    p3 (position h p z) = foldedLabel h (p.atXY z.1 z.2) := by
  cases p with
  | b => rfl
  | u i => rw [Plate.atXY,at_u]; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl
  | l i => rw [Plate.atXY,at_l]; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl
  | e i => rw [Plate.atXY,at_e]; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl
  | f i => rw [Plate.atXY,at_f]; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl

def folding (h : ℝ) (p : Plate) : Paper →ᵃ[ℝ] Space :=
  p3.toLinearEquiv.toAffineEquiv.toAffineMap.comp ((position h p).comp (back h p))

theorem folding_eq (h : ℝ) (p : Plate) (z : plane) :
    folding h p (toPaper h p z) = foldedLabel h (p.atXY z.1 z.2) := by
  change p3 (position h p (back h p (toPaper h p z))) = _
  rw [back_eq,Homeomorph.symm_apply_apply,position_eq]

end Aff

def piece (h : ℝ) (p : Plate) := toPaper h p '' region h p

theorem piece_compact (h : ℝ) (p : Plate) : IsCompact (piece h p) :=
  (region_compact h p).image (toPaper h p).continuous

theorem domain_pieces (h : ℝ) : domain h = ⋃ p, piece h p := by
  rw [domain_eq,layout_eq,image_iUnion]
  apply iUnion_congr
  intro p
  rw [tile,image_image]
  rfl

theorem piece_affine {h : ℝ} {fold : Paper → Space}
    (hev : ∀ a ∈ sheet h, fold (flatLabel h a) = foldedLabel h a) (p : Plate) :
    EqOn fold (Aff.folding h p) (piece h p) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [Aff.folding_eq,paper_eq]
  exact hev _ hz

theorem fold_cont {h : ℝ} {fold : Paper → Space}
    (hev : ∀ a ∈ sheet h, fold (flatLabel h a) = foldedLabel h a) :
    ContinuousOn fold (domain h) := by
  rw [domain_pieces]
  apply (locallyFinite_of_finite _).continuousOn_iUnion
  · exact fun p => (piece_compact h p).isClosed
  · exact fun p => (Aff.folding h p).continuous_of_finiteDimensional.continuousOn.congr
      (piece_affine hev p)

end Prism.Oma
