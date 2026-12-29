module

public import Prism.FlatChart

@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material Filter Topology

variable {p : Polygon} {h : ℝ}

theorem cap_closed (hp : CertifiedFace p) : IsClosed {z | panel p z} := by
  have he : {z | panel p z} = closure {w | material p w} := Set.ext hp.panel_eq
  rw [he]; exact isClosed_closure

theorem cap_compact (hp : CertifiedFace p) : IsCompact {z | panel p z} :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (cap_closed hp)
    (fun _ hz => let h := panel_gridBox hp.toProperFace hz; ⟨⟨h.1,h.2.1⟩,h.2.2⟩)

theorem cap_open (hp : CertifiedFace p) :
    interior {z | panel p z} = {z | material p z} := by
  refine Set.Subset.antisymm ?_ (interior_maximal (fun _ h => Or.inl h) (material_open p))
  intro z hz
  have hm : panel p z := interior_subset (s := {w | panel p w}) hz
  rcases hm with hm|⟨e,he,t,h0,h1,rfl⟩
  · exact hm
  have he' : Ioo (0:ℝ) 1 ⊆ interp e ⁻¹' (interior {w | panel p w})ᶜ := by
    intro t ht hi
    obtain ⟨w,⟨hw,h'⟩,hw'⟩ := (both_sides (hp.distinct he) (interp_onEdge e ht)
      (inter_mem (mem_interior_iff_mem_nhds.mp hi) (bank_side hp he ht))).2
    exact hw'.not_ge (h'.2.mp hw)
  have hc := closure_minimal he' (isOpen_interior.isClosed_compl.preimage (interp_cont e))
  rw [closure_Ioo zero_ne_one] at hc
  exact (hc (show t ∈ Icc (0:ℝ) 1 from ⟨h0,h1⟩) hz).elim

def leftE (i : Side) : ℝ := if i.2 then 0 else splitMark i
def rightE (i : Side) : ℝ := if i.2 then splitMark i else 1
def leftF (i : Side) : ℝ := if i.2 then splitMark i else 0
def rightF (i : Side) : ℝ := if i.2 then 1 else splitMark i

theorem endsE (i : Side) :
    leftE i < rightE i ∧ (∀ t, t ∈ Icc (leftE i) (rightE i) ↔ eIncl i t) ∧
    ∀ t, t ∈ Ioo (leftE i) (rightE i) ↔ eMark i t := by
  rcases i with ⟨a,b⟩; cases b <;> norm_num [leftE,rightE,eIncl,eMark,splitMark]

theorem endsF (i : Side) :
    leftF i < rightF i ∧ (∀ t, t ∈ Icc (leftF i) (rightF i) ↔ fIncl i t) ∧
    ∀ t, t ∈ Ioo (leftF i) (rightF i) ↔ fMark i t := by
  rcases i with ⟨a,b⟩; cases b <;> norm_num [leftF,rightF,fIncl,fMark,splitMark]

theorem regU (h : ℝ) (i : Side) : region h (.u i) = gHome i ⁻¹' {w | panel (U i) w} := rfl
theorem regL (h : ℝ) (i : Side) : region h (.l i) = gHome i ⁻¹' {w | panel (L i) w} := rfl
theorem regB (h : ℝ) : region h .b = {w | panel root w} := rfl

theorem regE (h : ℝ) (i : Side) :
    region h (.e i) = Icc 0 h ×ˢ Icc (leftE (mate i)) (rightE (mate i)) := by
  ext z
  exact and_congr Iff.rfl ((endsE _).2.1 z.2).symm

theorem regF (h : ℝ) (i : Side) :
    region h (.f i) = Icc (leftF i) (rightF i) ×ˢ Icc 0 h := by
  ext z
  exact and_congr ((endsF _).2.1 z.1).symm Iff.rfl

theorem region_compact (h : ℝ) (p : Plate) : IsCompact (region h p) := by
  cases p with
  | b => exact cap_compact (lower_certified none)
  | u i => rw [regU,(gHome i).isCompact_preimage]; exact cap_compact (upper_certified i)
  | l i => rw [regL,(gHome i).isCompact_preimage]; exact cap_compact (lower_certified (some i))
  | e i => rw [regE]; exact isCompact_Icc.prod isCompact_Icc
  | f i => rw [regF]; exact isCompact_Icc.prod isCompact_Icc

theorem region_spec (_hh : 0 < h) (p : Plate) (x y : ℝ) :
    (x,y) ∈ interior (region h p) ↔ match p with
      | .e i => x ∈ Ioo 0 h ∧ eMark (mate i) y
      | .f i => fMark i x ∧ y ∈ Ioo 0 h
      | _ => p.atXY x y ∈ Prism.inside squareTiles h := by
  cases p with
  | b => rw [regB,cap_open (show CertifiedFace root from lower_certified none)]; rfl
  | u i => rw [regU,← (gHome i).preimage_interior,cap_open (upper_certified i)]; rfl
  | l i =>
    rw [regL,← (gHome i).preimage_interior,cap_open (show CertifiedFace (L i) from lower_certified (some i))]
    rfl
  | e i =>
    rw [regE,interior_prod_eq,interior_Icc,interior_Icc]
    exact and_congr Iff.rfl ((endsE _).2.2 y)
  | f i =>
    rw [regF,interior_prod_eq,interior_Icc,interior_Icc]
    exact and_congr ((endsF _).2.2 x) Iff.rfl

theorem region_inside (hh : 0 < h) (p : Plate) {z : ℝ × ℝ} (hz : z ∈ interior (region h p)) :
    p.atXY z.1 z.2 ∈ Prism.inside squareTiles h := by
  obtain ⟨x,y⟩ := z
  rw [region_spec hh] at hz
  cases p with
  | b | u _ | l _ => exact hz
  | e _ => exact ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  | f _ => exact ⟨hz.1,Ioo_subset_Icc_self hz.2⟩

theorem cap_dense (hp : CertifiedFace p) :
    closure (interior {z | panel p z}) = {z | panel p z} := by
  rw [cap_open hp]; exact (Set.ext hp.panel_eq).symm

theorem region_dense (hh : 0 < h) (p : Plate) : closure (interior (region h p)) = region h p := by
  cases p with
  | b => exact cap_dense (lower_certified none)
  | u i =>
    rw [regU,← (gHome i).preimage_interior,← (gHome i).preimage_closure,cap_dense (upper_certified i)]
  | l i =>
    rw [regL,← (gHome i).preimage_interior,← (gHome i).preimage_closure,
      cap_dense (show CertifiedFace (L i) from lower_certified (some i))]
  | e i => rw [regE,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo hh.ne,closure_Ioo (endsE (mate i)).1.ne]
  | f i => rw [regF,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo hh.ne,closure_Ioo (endsF i).1.ne]

end Prism.Oma
