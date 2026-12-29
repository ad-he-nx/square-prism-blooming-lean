module

public import Prism.Hinges
public import Prism.FoldTrace
public import Prism.Drawing
public import Prism.Material

/-! The prescribed-net obstruction in the labelled polygon formulation.
All plate positions may move. No continuity of a derivative or
monotonicity of a hinge is assumed. -/
@[expose] public noncomputable section
namespace Prism
open Poly Set

structure VerifiedDrawing (h : ℝ) : Prop where
  solid : Solid.Certified h
  lower_root : ProperFace root
  lower_leaves : ∀ i, ProperFace (L i)
  upper : ∀ i, ProperFace (U i)
  cut_lower : ∀ i, ProperArc (lowerArc i) (edgeF i).2 (edgeF i).1
  cut_upper : ∀ b, ProperArc (upperArc b) (edgeE (b,true)).2 (edgeF (b,false)).1
  cut_middle : ProperArc spine V W
  disjoint_lower : ∀ {i j}, i ≠ j → Disjoint (support (lowerArc i)) (support (lowerArc j))
  disjoint_upper : Disjoint (support (upperArc false)) (support (upperArc true))
  disjoint_middle : ∀ b, Disjoint (support (upperArc b)) (support spine)
  alternating : visits.Nodup ∧ visits.length = 8 ∧
    tour.map List.head? = visits.dropLast.map some ∧ tour.map List.getLast? = visits.tail.map some
  folded_rigid : rigid h (origin h)
  flat_rigid : rigid h (spread h)
  full : place (origin h) '' sheet h = frontier (Solid.box h)
  uncut : BijOn (place (origin h)) (inside squareTiles h) (frontier (Solid.box h) \ cutTrace h)
  seam : ∀ {a b}, a ∈ inside squareTiles h → b ∈ sheet h →
    place (origin h) a = place (origin h) b → Glued h a b
  planar : ∀ a, (place (spread h) a).Z = 0
  flat_exact : ∀ {a b}, a ∈ sheet h → b ∈ sheet h →
    (place (spread h) a = place (spread h) b ↔ Glued h a b)
  flat_injective : Unobstructed squareTiles h (spread h)

theorem verified {h : ℝ} (hh : 0 < h) : VerifiedDrawing h :=
  ⟨Solid.solid hh, root_face,leaf_face,upper_face,lowerArc_proper,upperArc_proper,
    spine_proper,lowerArc_separate,upperArc_separate,spine_separate,
    ⟨visits_once.1,visits_once.2.1,visits_once.2.2.1,visits_once.2.2.2.1⟩,
    origin_rigid h,spread_rigid h,covers hh,folded_bijection hh,folded_glued hh,
    Flat.planar h,spread_exact hh,ends hh⟩

theorem prescribed :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      VerifiedDrawing h ∧ ¬ MaterialBloom h := by
  obtain ⟨H,hH,hh⟩ := noBloom
  exact ⟨H,hH,fun h h0 h1 => ⟨verified h0,fun m => hh h h0 h1 (m.blooms h0)⟩⟩

end Prism
