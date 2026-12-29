module

public import Prism.MotionTimes
public import Prism.Trajectory
public import Prism.ForcingCore

/-! Selection of the first pair to reach the cut, the branch to inspect,
and one small-angle remote branch. -/
@[expose] public noncomputable section
namespace Prism
open Set MotionTimes AngleTest

def Hit {D : Tiles} {h ε : ℝ} (m : Trajectory D h ε) (i : Side) (a : Bool) (T : ℝ) : Prop :=
  T ∈ interval ∧ (m.upper i T).t.u = cut ∧ cut ≤ (m.upper (mate i) T).t.u ∧
  (m.upper (other i a) T).t.u ≤ cut ∧
    ∀ t ∈ Ico (0:ℝ) T, (m.upper i t).t.u < cut ∨ (m.upper (mate i) t).t.u < cut

theorem hit_exists {D : Tiles} {h ε : ℝ} (m : Trajectory D h ε) : ∃ i a T, Hit m i a T := by
  let w (b j : Bool) (t : ℝ) := (m.upper (b,j) t).t.u
  let pair (b : Bool) (t : ℝ) := min (w b false t) (w b true t)
  let score (t : ℝ) := max (pair false t) (pair true t)
  have hc : ∀ b j, ContinuousOn (w b j) interval := fun b j => (m.uc (b,j)).fst.fst
  have hp : ∀ b, ContinuousOn (pair b) interval := fun b => minCont (hc b false) (hc b true)
  have hs : ContinuousOn score interval := maxCont (hp false) (hp true)
  have h0 : score 0 ≤ cut := by
    have hc' := cosBounds.2
    unfold S at hc'
    simp only [score,pair,w,m.initU,min_self,max_self]
    change (0:ℝ) ≤ cut
    unfold cut
    linarith only [hc']
  have h1 : cut ≤ score 1 := by
    obtain ⟨b,hb⟩ := m.finalU
    have hp : cut ≤ pair b 1 := le_min (hb false) (hb true)
    cases b
    · exact hp.trans (le_max_left _ _)
    · exact hp.trans (le_max_right _ _)
  obtain ⟨T,hT,eq,prior⟩ := firstLevel zero_le_one hs h0 h1
  obtain ⟨b,hb,hb'⟩ : ∃ b, pair b T = cut ∧ pair (!b) T ≤ cut := by
    rcases max_eq_iff.mp eq with ⟨e,l⟩|⟨e,l⟩
    · exact ⟨false,e,l.trans e.le⟩
    · exact ⟨true,e,l.trans e.le⟩
  obtain ⟨j,hj,hj'⟩ : ∃ j, w b j T = cut ∧ cut ≤ w b (!j) T := by
    rcases min_eq_iff.mp hb with ⟨e,l⟩|⟨e,l⟩
    · exact ⟨false,e,e.ge.trans l⟩
    · exact ⟨true,e,e.ge.trans l⟩
  obtain ⟨a,ha⟩ : ∃ a, (m.upper (other (b,j) a) T).t.u ≤ cut := by
    cases j
    · rcases min_le_iff.mp hb' with e|e
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    · rcases min_le_iff.mp hb' with e|e
      · exact ⟨true,e⟩
      · exact ⟨false,e⟩
  refine ⟨(b,j),a,T,hT,hj,hj',ha,?_⟩
  intro t ht
  have hx : pair b t < cut := by
    have H := max_lt_iff.mp (prior t ht)
    cases b
    · exact H.1
    · exact H.2
  cases j
  · exact min_lt_iff.mp hx
  · exact (min_lt_iff.mp hx).symm

theorem Hit.tail {D : Tiles} {h ε T : ℝ} {m : Trajectory D h ε} {i : Side} {a : Bool}
    (hh : Hit m i a T) (hr : 0.99 ≤ (m.upper (mate i) T).t.u) :
    ∃ L ∈ Icc (0:ℝ) T, (L = 0 ∨ (m.upper i L).t.u = cut ∧ (m.upper (mate i) L).t.u ≤ cut) ∧
      ∀ t ∈ Icc L T, (m.upper i t).t.u ≤ cut := by
  have sub : Icc (0:ℝ) T ⊆ interval := Icc_subset_Icc le_rfl hh.1.2
  have hcut : cut < (m.upper (mate i) T).t.u := by unfold cut; linarith only [hr,cLo]
  exact primary hh.1.1 ((m.uc i).fst.fst.mono sub) ((m.uc (mate i)).fst.fst.mono sub)
    hh.2.1 hcut hh.2.2.2.2

end Prism
