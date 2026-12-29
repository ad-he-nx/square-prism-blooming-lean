module

public import Prism.Cuts
public import Prism.Patches

/-! Exact verification that the specified polygons carry all motion tests. -/
@[expose] public noncomputable section
namespace Prism
open Poly AngleTest

namespace Poly.Rect

def swap (r : Rect) : Rect := ⟨r.south, r.north, r.west, r.east⟩
def spin (r : Rect) : Rect :=
  ⟨scale-r.east, scale-r.west, scale-r.north, scale-r.south⟩
def chart (i : Side) (r : Rect) : Rect :=
  let v := if i.2 then r else r.swap
  if i.1 then v.spin else v

theorem on_grid {r : Rect} {z : plane} (hz : r.holds z)
    (hx : r.east ≤ scale) (hy : r.north ≤ scale) : square z := by
  obtain ⟨hw,he,hs,hn⟩ := hz
  have hh : val scale = 1 := by norm_num [val,scale]
  refine ⟨lt_of_le_of_lt ?_ hw, ?_, lt_of_le_of_lt ?_ hs, ?_⟩
  · unfold val; positivity
  · rw [← hh]; exact he.trans_le (val_mono hx)
  · unfold val; positivity
  · rw [← hh]; exact hn.trans_le (val_mono hy)

private theorem halfturn {k : ℕ} (h : k ≤ scale) : val (scale-k) = 1-val k := by
  unfold val
  rw [Nat.cast_sub h]
  norm_num [scale]
  ring

theorem on_spin {r : Rect} {x y : ℝ} (hz : r.holds (x,y))
    (hx : r.east ≤ scale) (hy : r.north ≤ scale) : r.spin.holds (1-x,1-y) := by
  obtain ⟨hw,he,hs,hn⟩ := hz
  have h₁ : r.west ≤ scale := le_trans
    (le_of_not_gt (fun h => ((hw.trans he).not_ge (val_mono h.le)))) hx
  have h₂ : r.south ≤ scale := le_trans
    (le_of_not_gt (fun h => ((hs.trans hn).not_ge (val_mono h.le)))) hy
  simp only [spin, holds, halfturn h₁, halfturn h₂, halfturn hx, halfturn hy, sub_lt_sub_iff_left]
  exact ⟨he,hw,hn,hs⟩

theorem from_local {i : Side} {p : Polygon} {x y : ℝ} (r : Rect)
    (hg : r.east ≤ scale ∧ r.north ≤ scale) (hc : (chart i r).cert p = true)
    (hz : r.holds (x,y)) : material p (G i x y) := by
  have hw : (chart i r).holds (G i x y) := by
    have hu : r.swap.holds (y,x) := ⟨hz.2.2.1,hz.2.2.2,hz.1,hz.2.1⟩
    rcases i with ⟨a,b⟩
    cases a <;> cases b
    · exact hu
    · exact hz
    · exact on_spin hu hg.2 hg.1
    · exact on_spin hz hg.1 hg.2
  refine ⟨on_grid hw ?_ ?_, subset_inside hc hw⟩
  · rcases i with ⟨a,b⟩
    cases a <;> cases b
    · exact hg.2
    · exact hg.1
    · exact Nat.sub_le _ _
    · exact Nat.sub_le _ _
  · rcases i with ⟨a,b⟩
    cases a <;> cases b
    · exact hg.1
    · exact hg.2
    · exact Nat.sub_le _ _
    · exact Nat.sub_le _ _

end Poly.Rect

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem squarePatches : Patches squareTiles where
  coreL := by
    intro i x y hx hx₁ hy hy₁
    change material (L i) (G i x y)
    apply Rect.from_local ⟨38900000000000000, 221100000000000000, 3700000, 18100000000000000⟩
    · decide +kernel
    · rcases i with ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
    · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  coreU := by
    intro i x y hx hx₁ hy hy₁
    change material (U (mate i)) (G i x y)
    apply Rect.from_local ⟨38900000000000000, 221100000000000000, 3700000, 18100000000000000⟩
    · decide +kernel
    · rcases i with ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
    · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  baseE := by
    intro i x y hx hy hy₁
    change material (root) (G i x y)
    rcases i with ⟨a,b⟩
    cases b
    · rw [abs_le] at hx
      apply Rect.from_local ⟨194000000000000000, 206000000000000000, 0, 3700000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [abs_le] at hx
      apply Rect.from_local ⟨44000000000000000, 56000000000000000, 0, 3700000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  mateE := by
    intro i x y hx hy hy₁
    change material (U (mate i)) (G i x y)
    rcases i with ⟨a,b⟩
    cases b
    · rw [abs_le] at hx
      apply Rect.from_local ⟨194000000000000000, 206000000000000000, 0, 18100000000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [abs_le] at hx
      apply Rect.from_local ⟨44000000000000000, 56000000000000000, 0, 18100000000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  leafF := by
    intro i x y hx hy hy₁
    rw [abs_le] at hx
    change material (L i) (G i x y)
    apply Rect.from_local ⟨94000000000000000, 106000000000000000, 0, 18100000000000000⟩
    · decide +kernel
    · rcases i with ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
    · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  parentF := by
    intro i x y hx hy hy₁
    rw [abs_le] at hx
    change material (U i) (G i x y)
    apply Rect.from_local ⟨94000000000000000, 106000000000000000, 0, 3700000⟩
    · decide +kernel
    · rcases i with ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
    · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  remoteL := by
    intro i a x y hx hy hy₁
    change material (L i) (G i x y)
    cases a
    · simp [remoteX] at hx
      apply Rect.from_local ⟨299900000000000000, 710100000000000000, 190000, 25100000000000000⟩
      · decide +kernel
      · rcases i with ⟨u,b⟩; cases u <;> cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp [remoteX] at hx
      apply Rect.from_local ⟨239900000000000000, 260100000000000000, 190000, 25100000000000000⟩
      · decide +kernel
      · rcases i with ⟨u,b⟩; cases u <;> cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  remoteU := by
    intro i a x y hx hy hy₁
    change material (U (other i a)) (G i x y)
    cases a
    · simp [remoteX] at hx
      apply Rect.from_local ⟨299900000000000000, 710100000000000000, 190000, 25100000000000000⟩
      · decide +kernel
      · rcases i with ⟨u,b⟩; cases u <;> cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp [remoteX] at hx
      apply Rect.from_local ⟨239900000000000000, 260100000000000000, 190000, 25100000000000000⟩
      · decide +kernel
      · rcases i with ⟨u,b⟩; cases u <;> cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  root := by
    intro i x y h
    change material (root) (G i x y)
    rcases i with ⟨a,b⟩
    cases b
    · simp [lowerRoot] at h
      apply Rect.from_local ⟨229999999995000000, 231000000000000000, 0, 1000000000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp [lowerRoot] at h
      apply Rect.from_local ⟨2999999999950000, 4000000000000000, 0, 390000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  tip := by
    intro i x y h
    change material (L i) (G i x y)
    rcases i with ⟨a,b⟩
    cases b
    · simp [lowerTip] at h
      apply Rect.from_local ⟨229000000000000000, 229999999995000000, 100000000000, 30000000000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp [lowerTip] at h
      apply Rect.from_local ⟨2000000000000000, 2999999999950000, 10000000000, 400000000000⟩
      · decide +kernel
      · cases a <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  primaryEven := by
    intro b x y hp
    change material (U (b,false)) (G (b,false) y x)
    rcases hp with h|h
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨29999999999500000, 30000000000500000, 0, 31000000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨1000000, 271000000000000000, 269000000000000000, 269999999995000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  primaryOdd := by
    intro b x y hp
    change material (U (b,true)) (G (b,false) y x)
    rcases hp with h|h
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨29000000000000000, 29999999999500000, 10000000000, 31000000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨0, 271000000000000000, 269999999995000000, 271000000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  otherEven := by
    intro b x y hp
    change material (U (b,false)) (G (b,false) y (1-x))
    rcases hp with h|h
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨2999999999998000, 4000000000000000, 996000000000000000, 999550000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨2000000000000000, 13000000000000000, 988000000000010000, 990000000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  otherOdd := by
    intro b x y hp
    change material (U (!b,true)) (G (b,false) y (1-x))
    rcases hp with h|h
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨2900000000000000, 2999999999996000, 996000000000000000, 999550000000000000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨hx,hx₁,hy,hy₁⟩ := h
      apply Rect.from_local ⟨2000000000000000, 13000000000000000, 987000000000000000, 988000000000005000⟩
      · decide +kernel
      · cases b <;> decide +kernel
      · norm_num [Rect.holds, val, scale, S, F, E, abs_le, remoteX] at *
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Prism
