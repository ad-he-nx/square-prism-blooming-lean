module

public import Prism.Coordinates
public import Prism.Drawing
public import Prism.MaterialData

@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture Material

structure Chart (h : ℝ) (fold : Paper → Space) : Prop where
  eval : ∀ a ∈ sheet h, fold (flatLabel h a) = foldedLabel h a
  inside : interior (domain h) = flatLabel h '' Prism.inside squareTiles h
  cont : ContinuousOn fold (domain h)

def region (h : ℝ) (p : Plate) : Set (ℝ × ℝ) := {z | p.domain h z.1 z.2}

def paperAt (h : ℝ) (p : Plate) (z : ℝ × ℝ) := flatLabel h (p.atXY z.1 z.2)

def patch (h : ℝ) (p : Plate) : Set Paper := paperAt h p '' interior (region h p)

end Prism.Oma
