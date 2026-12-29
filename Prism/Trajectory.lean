module

public import Prism.Patches
@[expose] public noncomputable section
open Set Filter Topology
namespace Prism
abbrev interval := Icc (0:ℝ) 1
def foldedStep (h : ℝ) : Step := ((0,1,0),(1,0),(0,h))
structure Trajectory (D : Tiles) (h ε : ℝ) where
  upper : Side → ℝ → Step
  lower : Side → ℝ → Step
  uc : ∀ i, ContinuousOn (upper i) interval
  lc : ∀ i, ContinuousOn (lower i) interval
  initU : ∀ i, upper i 0 = foldedStep h
  initL : ∀ i, lower i 0 = foldedStep h
  finalU : ∃ b, ∀ j, cut ≤ (upper (b,j) 1).t.u
  okU : ∀ i t, t ∈ interval → (upper i t).OK ε
  okL : ∀ i t, t ∈ interval → (lower i t).OK ε
  safe : ∀ i a t, t ∈ interval → Safe D i a (upper i t) (lower i t) (upper (mate i) t) (upper (other i a) t)
  pos : 0 < h
  small : ε ≤ 0.00000000000001

theorem Step.OK.mono {p : Step} {ε δ : ℝ} (h : p.OK ε) (hle : ε ≤ δ) : p.OK δ :=
  ⟨h.valid,h.unit,h.hc.trans hle,h.hs.trans hle,h.hx.trans hle,h.hz.trans hle⟩
end Prism
