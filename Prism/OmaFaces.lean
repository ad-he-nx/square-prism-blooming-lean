module

public import Prism.OmaBox

/-! Each coordinate face of the solid is exposed and has affine
dimension two. The statements include both supporting levels. -/
@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture

def xFace (h x : ℝ) : Set Space := block {x} (Icc 0 1) (Icc 0 h)
def yFace (h y : ℝ) : Set Space := block (Icc 0 1) {y} (Icc 0 h)
def zFace (z : ℝ) : Set Space := block (Icc 0 1) (Icc 0 1) {z}

theorem dim_xFace {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (xFace h x)) = 2 := by
  rw [xFace,dim_block (singleton_nonempty _) (nonempty_Icc.mpr zero_le_one)
    (nonempty_Icc.mpr hh.le),dim_point,dim_range zero_lt_one,dim_range hh]

theorem dim_yFace {h : ℝ} (hh : 0 < h) (y : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (yFace h y)) = 2 := by
  rw [yFace,dim_block (nonempty_Icc.mpr zero_le_one) (singleton_nonempty _)
    (nonempty_Icc.mpr hh.le),dim_point,dim_range zero_lt_one,dim_range hh]

theorem dim_zFace (z : ℝ) : Module.finrank ℝ (vectorSpan ℝ (zFace z)) = 2 := by
  rw [zFace,dim_block (nonempty_Icc.mpr zero_le_one) (nonempty_Icc.mpr zero_le_one)
    (singleton_nonempty _),dim_point,dim_range zero_lt_one]

private theorem exposed_at {B F : Set Space} {a b : ℝ} (i : Fin 3)
    (hc : ∀ w ∈ B, w i ∈ Icc 0 b) (ha : a = 0 ∨ a = b)
    (he : ∀ w, w ∈ F ↔ w ∈ B ∧ w i = a) : IsExposed ℝ B F := by
  rintro ⟨q,hq⟩
  obtain ⟨hq,heq⟩ := (he q).mp hq
  rcases ha with rfl|rfl
  · refine ⟨-EuclideanSpace.proj i,?_⟩
    ext x
    rw [he x]
    change x ∈ B ∧ x i = 0 ↔ x ∈ B ∧ ∀ y ∈ B, -y i ≤ -x i
    refine and_congr_right (fun hx => ⟨?_,?_⟩)
    · intro he y hy
      rw [he]
      exact neg_le_neg (hc y hy).1
    · intro hm
      exact le_antisymm ((neg_le_neg_iff.mp (hm q hq)).trans heq.le) (hc x hx).1
  · refine ⟨EuclideanSpace.proj i,?_⟩
    ext x
    rw [he x]
    change x ∈ B ∧ x i = a ↔ x ∈ B ∧ ∀ y ∈ B, y i ≤ x i
    refine and_congr_right (fun hx => ⟨?_,?_⟩)
    · intro he y hy
      rw [he]
      exact (hc y hy).2
    · intro hm
      exact le_antisymm (hc x hx).2 (heq.ge.trans (hm q hq))

theorem exposed_xFace {h x : ℝ} (hx : x = 0 ∨ x = 1) :
    IsExposed ℝ (body h) (xFace h x) := by
  apply exposed_at 0 (fun _ hw => (body_mem.mp hw).1) hx
  intro w
  rw [xFace,block_mem,body_mem,mem_singleton_iff]
  have hw : x ∈ Icc (0:ℝ) 1 := by rcases hx with rfl|rfl <;> simp
  exact ⟨fun ⟨e,hm⟩ => ⟨⟨e.symm ▸ hw,hm⟩,e⟩,fun ⟨hm,e⟩ => ⟨e,hm.2⟩⟩

theorem exposed_yFace {h y : ℝ} (hy : y = 0 ∨ y = 1) :
    IsExposed ℝ (body h) (yFace h y) := by
  apply exposed_at 1 (fun _ hw => (body_mem.mp hw).2.1) hy
  intro w
  rw [yFace,block_mem,body_mem,mem_singleton_iff]
  have hw : y ∈ Icc (0:ℝ) 1 := by rcases hy with rfl|rfl <;> simp
  exact ⟨fun ⟨hm,e,hz⟩ => ⟨⟨hm,e.symm ▸ hw,hz⟩,e⟩,
    fun ⟨hm,e⟩ => ⟨hm.1,e,hm.2.2⟩⟩

theorem exposed_zFace {h z : ℝ} (hh : 0 < h) (hz : z = 0 ∨ z = h) :
    IsExposed ℝ (body h) (zFace z) := by
  apply exposed_at 2 (fun _ hw => (body_mem.mp hw).2.2) hz
  intro w
  rw [zFace,block_mem,body_mem,mem_singleton_iff]
  have hw : z ∈ Icc (0:ℝ) h := by rcases hz with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  exact ⟨fun ⟨hm,hn,e⟩ => ⟨⟨hm,hn,e.symm ▸ hw⟩,e⟩,
    fun ⟨hm,e⟩ => ⟨hm.1,hm.2.1,e⟩⟩

end Prism.Oma
