module

public import Prism.Corner
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
The local edge and corner arguments give a connectedness proof for
every certified face. This step avoids any reliance on an unformalized
Jordan curve theorem. In an open separation, one part must touch every
edge. Any other nonempty part must touch some edge as well, a contradiction.
-/

@[expose] public noncomputable section
namespace Prism.Poly

open Set Filter Topology
variable {p : Polygon} {a b : Set plane}

private theorem walk (u v : Vertex) (xs : List Vertex) :
    (List.zip (u::xs) (xs ++ [v])).IsChain (fun e f => e.2 = f.1) := by
  induction xs generalizing u with
  | nil => simp
  | cons w xs ih =>
    specialize ih w
    cases xs with
    | nil => simp
    | cons x ys =>
      simp only [List.cons_append,List.zip_cons_cons,List.isChain_cons_cons] at ih ⊢
      exact ⟨trivial,ih⟩

theorem edges_chain (p : Polygon) :
    (edgeList p).IsChain (fun e f => e.2 = f.1) := by
  cases p with
  | nil => simp [edgeList]
  | cons u xs => exact walk u u xs

private theorem travels (h : Separation p a b) (hp : CertifiedFace p) (es : List Segment)
    (hs : es ⊆ edgeList p) (hw : es.IsChain (fun e f => e.2 = f.1)) :
    ∀ e ∈ es, ∀ f ∈ es, Touches a e ↔ Touches a f := by
  induction es with
  | nil => simp
  | cons u us ih =>
    have H (g) (hg : g ∈ u::us) : Touches a u ↔ Touches a g := by
      rcases List.mem_cons.mp hg with rfl|hg'
      · rfl
      cases us with
      | nil => simp at hg'
      | cons v vs =>
        have hu : u ∈ edgeList p := hs List.mem_cons_self
        have hv : v ∈ edgeList p := hs (List.mem_cons_of_mem u List.mem_cons_self)
        exact (h.transmit hp hu hv hw.rel).trans
          (ih (fun _ hx => hs (List.mem_cons_of_mem _ hx)) hw.of_cons _ List.mem_cons_self _ hg')
    exact fun e he f hf => (H e he).symm.trans (H f hf)

theorem CertifiedFace.preconnected (hp : CertifiedFace p) :
    IsPreconnected {z | material p z} := by
  intro u v hu hv hs hx hy
  by_contra ht
  let m := {z | material p z}
  have h : Separation p (m ∩ u) (m ∩ v) := by
    refine ⟨(material_open p).inter hu,(material_open p).inter hv,?_,?_⟩
    · ext w
      exact ⟨fun hw => (hs hw).imp (fun h => ⟨hw,h⟩) (fun h => ⟨hw,h⟩),
        fun hh => hh.elim And.left And.left⟩
    · exact disjoint_left.mpr (fun x ha hb => ht ⟨x,ha.1,ha.2,hb.2⟩)
  obtain ⟨e,he,ha⟩ := h.occurs hp hx
  obtain ⟨f,hf,hb⟩ := h.flip.occurs hp hy
  have hh := travels h hp (edgeList p) (fun _ h => h) (edges_chain _) e he f hf
  exact h.exclusive hp hf (hh.mp ha) hb

theorem CertifiedFace.connected (hp : CertifiedFace p) :
    IsConnected {z | material p z} := by
  refine ⟨?_,hp.preconnected⟩
  have hn : (edgeList p) ≠ [] := by
    intro h
    have H := firsts p
    have hl := hp.length
    rw [h,List.map_nil] at H
    rw [←H] at hl
    simp at hl
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨x,_,hx⟩ := mem_closure_iff.mp (edge_mem_closure hp he (left_end _))
    _ isOpen_univ (mem_univ _)
  exact ⟨x,hx⟩

theorem CertifiedFace.pathConnected (hp : CertifiedFace p) :
    IsPathConnected {z | material p z} := by
  let : LocallyPathConnectedSpace plane :=
    LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
      (fun x r hr => (convex_ball x r).isPathConnected ⟨x,Metric.mem_ball_self hr⟩)
  exact (material_open p).isConnected_iff_isPathConnected.mp hp.connected

theorem CertifiedFace.closed_connected (hp : CertifiedFace p) :
    IsConnected {z | panel p z} := by
  have he : {w | panel p w} = closure {w | material p w} := Set.ext hp.panel_eq
  rw [he]
  exact hp.connected.closure

theorem upper_connected (i : Side) : IsConnected {z | material (U i) z} :=
  (upper_certified i).connected

theorem lower_connected (j : Option Side) : IsConnected {z | material (lowerPiece j) z} :=
  (lower_certified j).connected

theorem upper_pathConnected (i : Side) : IsPathConnected {z | material (U i) z} :=
  (upper_certified i).pathConnected

theorem lower_pathConnected (j : Option Side) : IsPathConnected {z | material (lowerPiece j) z} :=
  (lower_certified j).pathConnected

end Prism.Poly
