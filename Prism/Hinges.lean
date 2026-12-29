module

public import Prism.Free
public import Prism.Obstruction

/-! Any blooming gives an admissible trajectory in the obstruction theorem. -/
@[expose] public noncomputable section
namespace Prism
open Set Poly

def encode (h : ℝ) (A B : Dir) : Step := act h (recover A B)

theorem encoded {A B : Dir} (h : ℝ) (hd : DirectionOK A B) :
    encode h A B = (clip (recover A B),B,h*A.1,h*A.2) := by
  unfold encode act; rw [recover_rotate hd,(recover_fst hd).1,(recover_fst hd).2]

theorem encodedPlaced {h : ℝ} {s : Scene} (hs : rigid h s)
    (hu : ∀ i, FreeDir h (s i).A (s i).B) (hl : ∀ i, FreeDir h (s i).J (s i).K) :
    Placed h s (fun i => encode h (s i).A (s i).B) (fun i => encode h (s i).J (s i).K) := by
  have w := prePlaced hs
  constructor
  · intro i x y; rw [encoded _ (hu i).1]; exact w.U i x y
  · intro i x y; rw [encoded _ (hu i).1,encoded _ (hl i).1]; exact w.L i x y
  · intro i t y; rw [encoded _ (hu i).1]; exact w.E i t y
  · intro i x t; rw [encoded _ (hu i).1,encoded _ (hl i).1]; exact w.F i x t

theorem encode_cont {A B : ℝ → Dir} {h : ℝ} (ha : ContinuousOn A interval)
    (hb : ContinuousOn B interval) (hd : ∀ t ∈ interval, FreeDir h (A t) (B t)) :
    ContinuousOn (fun t => encode h (A t) (B t)) interval :=
  act_continuousOn h _ _ (recover_continuous ha hb (fun t ht => (hd t ht).1))
    (fun t ht => recover_legal (hd t ht).1)

theorem initialEncode (h : ℝ) : encode h (0,1) (1,0) = foldedStep h := by
  rw [encode,recover_init]
  norm_num [act,foldedStep,clip,Turn.u,Turn.s,Turn.c,rotate]

theorem finalEncode (h : ℝ) : (encode h (-1,0) (-1,0)).t.u = 2 := by
  rw [encode,recover_final]
  norm_num [act,clip,Step.t,Turn.u,Turn.s,Turn.c,rotate]

theorem initialJ (h : ℝ) : (initial h).J = (0,1) ∧ (initial h).K = (1,0) := by
  norm_num [initial,Branch.J,Branch.K,Pt.X,Pt.Y,Pt.Z]

theorem realization {D : Tiles} {h : ℝ} (hd : Patches D) (hh : 0 < h) (hl : h < width)
    (hs : h / width ≤ 0.00000000000001) (hb : Blooms D h) :
    Nonempty (Trajectory D h (h/width)) := by
  obtain ⟨path,hc,h0,h1,hp⟩ := hb
  have hu : ∀ i t, t ∈ interval → FreeDir h (path t i).A (path t i).B := by
    intro i t ht
    simpa only [mateMate] using upperFree hd hh hl (hp t ht).1 (hp t ht).2 (mate i)
  have hv : ∀ i t, t ∈ interval → FreeDir h (path t i).J (path t i).K :=
    fun i t ht => lowerFree hd hh hl (hp t ht).1 (hp t ht).2 i
  have ok : ∀ A B, FreeDir h A B → (encode h A B).OK (h/width) :=
    fun _ _ h' => act_ok (recover_legal h'.1) hh hl (by norm_num [width]) h'.2
  refine ⟨{
    upper := fun i t => encode h (path t i).A (path t i).B
    lower := fun i t => encode h (path t i).J (path t i).K
    uc := fun i => encode_cont (Branch.dirs (hc i)).1 (Branch.dirs (hc i)).2.1 (hu i)
    lc := fun i => encode_cont (Branch.dirs (hc i)).2.2.1 (Branch.dirs (hc i)).2.2.2 (hv i)
    initU := ?_
    initL := ?_
    finalU := ?_
    okU := fun i t ht => ok _ _ (hu i t ht)
    okL := fun i t ht => ok _ _ (hv i t ht)
    safe := ?_
    pos := hh
    small := hs }⟩
  · intro i; rw [h0]; exact initialEncode h
  · intro i; rw [h0,origin,(initialJ h).1,(initialJ h).2]; exact initialEncode h
  · refine ⟨false,fun j => ?_⟩
    rw [h1]
    exact le_trans (show cut ≤ 2 by unfold cut; linarith [AngleTest.cLo]) (finalEncode h).ge
  intro i a t ht
  have w := encodedPlaced (hp t ht).1 (fun j => hu j t ht) (fun j => hv j t ht)
  exact toSafe w hh (hp t ht).2 i a

theorem thinPrisms {D : Tiles} (hd : Patches D) :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H → ¬ Blooms D h := by
  obtain ⟨δ,hδ,contra⟩ := uniformObstruction hd
  have hw : 0 < width := by norm_num [width]
  refine ⟨min width (min (δ*width) (0.00000000000001*width)),by positivity,?_⟩
  intro h hh hh' hb
  obtain ⟨hl,hh''⟩ := lt_min_iff.mp hh'
  obtain ⟨he,hb'⟩ := lt_min_iff.mp hh''
  exact contra _ h ((div_lt_iff₀ hw).mpr he)
    (realization hd hh hl ((div_lt_iff₀ hw).mpr hb').le hb)

theorem noBloom : ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H → ¬ Blooms squareTiles h :=
  thinPrisms squarePatches

end Prism
