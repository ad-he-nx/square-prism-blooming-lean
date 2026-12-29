module

public import Prism.LayoutXY

/-! The two cap banks have a full material half-neighbourhood along each
open attachment interval. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material Filter Topology

variable {i : Side} {p : Polygon} {x : ℝ} {e : Segment}

theorem internal {z : plane} (hz : onEdge e z) (h0 : z ≠ point e.1)
    (h1 : z ≠ point e.2) : ∃ t ∈ Ioo (0:ℝ) 1, z = interp e t := by
  obtain ⟨t,ht,ht',he⟩ := hz
  change z = interp e t at he
  refine ⟨t,⟨?_,?_⟩,he⟩
  · rcases ht.eq_or_lt with he'|ht
    · subst t; exfalso; apply h0; simpa [interp,point] using he
    exact ht
  rcases ht'.eq_or_lt with he'|ht
  · subst t; exfalso; apply h1; simpa [interp,point] using he
  exact ht

theorem internalE (hx : eMark i x) :
    ∃ t ∈ Ioo (0:ℝ) 1, G i x 0 = interp (edgeE i) t := by
  have he := (endsE i).2.2 x
  have hh := (endsE i).2.1 x
  apply internal ((on_edgeE i _).mpr ⟨x,hh.mp (Ioo_subset_Icc_self (he.mpr hx)),rfl⟩)
  · rw [(rim_endpoints i).1]; intro eq
    have := congrArg Prod.fst ((gHome i).injective (a₁ := (x,0))
      (a₂ := ((if i.2 then 0 else 1),0)) eq)
    rcases i with ⟨a,b⟩; cases b <;> simp [eMark] at hx this <;> linarith
  rw [(rim_endpoints i).2.1]; intro eq
  have := congrArg Prod.fst ((gHome i).injective (a₁ := (x,0)) (a₂ := (splitMark i,0)) eq)
  simp only [eMark] at hx
  split at hx <;> simp only at this <;> linarith

theorem internalF (hx : fMark i x) :
    ∃ t ∈ Ioo (0:ℝ) 1, G i x 0 = interp (edgeF i) t := by
  have he := (endsF i).2.2 x
  have hh := (endsF i).2.1 x
  apply internal ((on_edgeF i _).mpr ⟨x,hh.mp (Ioo_subset_Icc_self (he.mpr hx)),rfl⟩)
  · rw [(rim_endpoints i).2.2.1]; intro eq
    have := congrArg Prod.fst ((gHome i).injective (a₁ := (x,0)) (a₂ := (splitMark i,0)) eq)
    simp only [fMark] at hx
    split at hx <;> simp only at this <;> linarith
  rw [(rim_endpoints i).2.2.2]; intro eq
  have := congrArg Prod.fst ((gHome i).injective (a₁ := (x,0))
    (a₂ := ((if i.2 then 1 else 0),0)) eq)
  rcases i with ⟨a,b⟩; cases b <;> simp [fMark] at hx this <;> linarith

theorem sideE (i : Side) (z : plane) (hz : 0 ≤ z.2) :
    0 ≤ side (edgeE i) (G i z.1 z.2) := by
  rcases i with ⟨b,c⟩; cases b <;> cases c <;>
    norm_num [edgeE,side,G,rim,turn,sub,val,scale] <;> linarith

theorem sideF (i : Side) (z : plane) (hz : 0 ≤ z.2) :
    0 ≤ side (edgeF i) (G i z.1 z.2) := by
  rcases i with ⟨b,c⟩; cases b <;> cases c <;>
    norm_num [edgeF,side,G,rim,turn,sub,val,scale] <;> linarith

theorem nearE (hp : CertifiedFace p) (he : edgeE i ∈ edgeList p) (hx : eMark i x) :
    ∀ᶠ z : plane in 𝓝 (x,0), 0 ≤ z.2 → panel p (G i z.1 z.2) := by
  obtain ⟨t,ht,hg⟩ := internalE hx
  have h := bank_side hp he ht; rw [← hg] at h
  have hc : Tendsto (gHome i) (𝓝 (x,0)) (𝓝 (G i x 0)) := (gHome i).continuous.tendsto _
  filter_upwards [hc.eventually h] with z hz
  exact fun hy => hz.2.mpr (sideE i z hy)

theorem nearF (hp : CertifiedFace p) (he : edgeF i ∈ edgeList p) (hx : fMark i x) :
    ∀ᶠ z : plane in 𝓝 (x,0), 0 ≤ z.2 → panel p (G i z.1 z.2) := by
  obtain ⟨t,ht,hg⟩ := internalF hx
  have h := bank_side hp he ht; rw [← hg] at h
  have hc : Tendsto (gHome i) (𝓝 (x,0)) (𝓝 (G i x 0)) := (gHome i).continuous.tendsto _
  filter_upwards [hc.eventually h] with z hz
  exact fun hy => hz.2.mpr (sideF i z hy)

end Prism.Oma
