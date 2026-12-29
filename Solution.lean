module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.GaugeRescale
public import Prism.Development

/-!
# A Counterexample to a Natural Strengthening of Connelly’s Blooming Conjecture

The definitions from `Paper` through `HasBlooming` adapt the Open Math Agents
statement by @Dolcruz. Copyright 2026 Guillaume Baud and the Left to Solve
contributors. See NOTICE-Open-Math-Agents.txt and LICENSE-Open-Math-Agents.txt.
https://github.com/lefttosolve2/open-math-agents/blob/36ff1f5735fc48ddce906f3806ddd9cc4b619412/statements/wp-connellys-blooming-conjecture.lean

The adaptation changes the namespace, specializes the imports, adds
documentation and states the negation with the original quantifier order.
The geometric family and its rational grid pattern are specific to this proof.

The question concerns a prescribed net. Cuts may cross facets. Distinct
boundary labels can meet, but an interior point must never coincide with
any other point of the disk. Only the motion of the cut material is at issue.
-/

@[expose] public noncomputable section

namespace SquarePrism

open Set

/-- The Euclidean label plane of the cut disk. -/
abbrev Paper := EuclideanSpace ℝ (Fin 2)

/-- The ambient Euclidean space of the motion. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The closed convex hull of three points in the label plane. -/
def triangle (v : Fin 3 → Paper) : Set Paper := convexHull ℝ (range v)

/-- A finite piecewise-affine parametrization of the folded surface by a closed disk.
The triangles describe polygonality of the cut pattern; they introduce no hinges. -/
def IsCutDisk (D : Set Paper) (folded : Paper → Space) : Prop :=
  Nonempty (D ≃ₜ Metric.closedBall (0 : Paper) 1) ∧ ContinuousOn folded D ∧
    ∃ cells : Finset (Fin 3 → Paper),
      D = ⋃ v ∈ cells, triangle v ∧
      ∀ v ∈ cells, (interior (triangle v)).Nonempty ∧
        ∃ a : Paper →ᵃ[ℝ] Space, EqOn folded a (triangle v)

/-- Material interiors are embedded. Coincident copies on the boundary account for
closed cut seams on the folded surface and possible boundary contact in a development. -/
def WithoutOverlap (D : Set Paper) (position : Paper → Space) : Prop :=
  ∀ x ∈ interior D, ∀ y ∈ D, position x = position y → x = y

/-- A connected piece of the interior of one original facet, after the cuts, moves
rigidly. Continuity extends this requirement to its edges. Using the material disk
keeps uncut hinges attached without welding together opposite banks of a cut. -/
def RigidOnPlates (P : Set Space) (D : Set Paper) (folded position : Paper → Space) : Prop :=
  ∀ F : Set Space, IsExposed ℝ P F → Module.finrank ℝ (vectorSpan ℝ F) = 2 →
    ∀ U : Set Paper, IsPreconnected U → U ⊆ interior D →
      MapsTo folded U (intrinsicInterior ℝ F) →
      ∀ x ∈ U, ∀ y ∈ U, dist (position x) (position y) = dist (folded x) (folded y)

/-- A particular cut surface and its nonoverlapping planar development. The disk
boundary can cut across a facet, as well as follow an edge of the polyhedron. -/
def IsNet (P : Set Space) (D : Set Paper) (folded flat : Paper → Space) : Prop :=
  IsCutDisk D folded ∧ folded '' D = frontier P ∧ WithoutOverlap D folded ∧
    ContinuousOn flat D ∧ RigidOnPlates P D folded flat ∧ WithoutOverlap D flat ∧
    ∀ x ∈ D, flat x 2 = 0

/-- A continuous motion of this very net, from its folded placement to its specified
planar placement. Time runs over the closed unit interval. -/
def HasBlooming (P : Set Space) (D : Set Paper) (folded flat : Paper → Space) : Prop :=
  ∃ motion : ℝ → Paper → Space,
    ContinuousOn (fun z : ℝ × Paper => motion z.1 z.2) (Icc 0 1 ×ˢ D) ∧
    EqOn (motion 0) folded D ∧ EqOn (motion 1) flat D ∧
    ∀ t ∈ Icc (0 : ℝ) 1, RigidOnPlates P D folded (motion t) ∧ WithoutOverlap D (motion t)

/-- Negative answer to the public question, with the original quantifier order. -/
theorem negative_answer :
    ¬ (∀ vertices : Finset Space, let P := convexHull ℝ (vertices : Set Space)
      (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
        IsNet P D folded flat → HasBlooming P D folded flat) := by
  exact OMA.S_wp_connellys_blooming_conjecture.negative_answer

/-- Cartesian triples, used to specify the solid and the cut. -/
abbrev Triple := ℝ × ℝ × ℝ

/-- Interpret a Cartesian triple as a point of Euclidean three-space. -/
def xyz (u : Triple) : Space := WithLp.toLp 2 ![u.1, u.2.1, u.2.2]

/-- The closed unit square prism of height `h`, in Cartesian coordinates. -/
def box (h : ℝ) : Set Triple := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 h)

/-- The standard inclusion of the label plane into the horizontal plane. -/
def flat (x : Paper) : Space := xyz (x 0, x 1, 0)

/-- The image of the disk lies in an affine plane with a nonzero normal.
The plane's location and orientation are unrestricted. -/
def PlanarOn (D : Set Paper) (m : Paper → Space) : Prop :=
  ∃ n : Triple, n ≠ 0 ∧ ∃ c : ℝ, ∀ x ∈ D,
    n.1 * m x 0 + n.2.1 * m x 1 + n.2.2 * m x 2 = c

/-- Integer coordinates on a grid with denominator 10^18. The first pair
describes the horizontal position, and the last coordinate measures the
fraction of the prism height. -/
abbrev Node := (ℕ × ℕ) × ℕ

/-- A directed straight segment between two grid nodes. -/
abbrev Link := Node × Node

/-- The common denominator of the grid. -/
abbrev scale : ℕ := 1000000000000000000

/-- The grid coordinate as a real fraction. -/
def val (k : ℕ) : ℝ := (k : ℝ) / scale

/-- A point at parameter `t` along a link, with only the vertical
coordinate scaled by `h`. -/
def along (h : ℝ) (e : Link) (t : ℝ) : Triple :=
  ((1-t)*val e.1.1.1 + t*val e.2.1.1, (1-t)*val e.1.1.2 + t*val e.2.1.2,
    h*((1-t)*val e.1.2 + t*val e.2.2))

/-- The union of the closed segments at height `h`. -/
def traceAt (h : ℝ) (edges : List Link) : Set Triple :=
  {p | ∃ e ∈ edges, p ∈ along h e '' Icc 0 1}

/-- Each link is nondegenerate and either lies on a cap or joins the caps
vertically. Exactly eight links change height, at distinct horizontal
positions. -/
def Pattern (edges : List Link) : Prop :=
  edges.length = 173 ∧
  edges.all (fun e => e.1 != e.2 &&
    (e.1.2 == 0 || e.1.2 == scale) && (e.2.2 == 0 || e.2.2 == scale) &&
    (e.1.2 == e.2.2 || e.1.1 == e.2.1)) = true ∧
  (edges.filter (fun e => e.1.2 != e.2.2)).length = 8 ∧
  ((edges.filter (fun e => e.1.2 != e.2.2)).map (fun e => e.1.1)).Nodup

/-- The geometric counterexamples of Theorem 1. One fixed pattern of
173 segments gives a net for every positive height. A simple cut connects
opposite top corners and visits all eight vertices. Its complement in the
surface is precisely the folded image of the disk interior. At sufficiently
small heights the same folded net admits no motion to any planar placement,
including the prescribed injective horizontal development. -/
theorem square_prism :
    ∃ edges : List Link, Pattern edges ∧ ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h →
      let P := xyz '' box h
      (∃ V : Finset Space, V.card = 8 ∧ convexHull ℝ (V : Set Space) = P ∧
        (interior P).Nonempty) ∧
      ∃ (D : Set Paper) (folded : Paper → Space) (γ : ℝ → Triple),
        Continuous γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 = (0,0,h) ∧ γ 1 = (1,1,h) ∧
        γ '' Icc 0 1 = traceAt h edges ∧
        {0,1} ×ˢ ({0,1} ×ˢ {0,h}) ⊆ γ '' Icc 0 1 ∧
        γ '' Icc 0 1 ⊆ frontier (box h) ∧
        folded '' interior D = frontier P \ xyz '' (γ '' Icc 0 1) ∧
        Function.Injective flat ∧ IsNet P D folded flat ∧
        (h < H → ¬ HasBlooming P D folded flat ∧
          ∀ m : Paper → Space, PlanarOn D m → ¬ HasBlooming P D folded m) := by
  refine ⟨Prism.Polyline.route, ?_, ?_⟩
  · unfold Pattern
    set_option maxRecDepth 8192 in
      decide +kernel
  obtain ⟨H, hH, confined⟩ := Prism.Material.confinement
  refine ⟨H, hH, fun h h0 => ?_⟩
  obtain ⟨_, ⟨γ, cont, simple, trace_eq, start, finish⟩, vertices,
    folded, chart, surface, inj, net⟩ := Prism.development h0
  refine ⟨Prism.Oma.polyhedral_body h0, Prism.Oma.domain h, folded, γ, cont,
    simple, start, finish, ?_, ?_, ?_, ?_, inj, net, ?_⟩
  · rw [trace_eq]
    exact (Prism.Polyline.span_trace h0).symm
  · rw [trace_eq]
    exact vertices
  · rw [trace_eq]
    exact Prism.cut_on_boundary h0
  · rw [trace_eq]
    exact surface
  intro small
  have blocked : ∀ m : Paper → Space, PlanarOn (Prism.Oma.domain h) m →
      ¬ HasBlooming (xyz '' box h) (Prism.Oma.domain h) folded m := by
    intro m plane
    apply Prism.forbid_plane h0 chart _ plane
    intro f motion initial
    obtain ⟨_, _, _, _, _, close⟩ := confined h h0 small f motion initial
    obtain ⟨j, hj, _⟩ := close 1 ⟨zero_le_one, le_rfl⟩ false
    exact ⟨j, hj⟩
  exact ⟨blocked flat (Prism.flat_planar _), blocked⟩

end SquarePrism

#print axioms SquarePrism.negative_answer
#print axioms SquarePrism.square_prism
