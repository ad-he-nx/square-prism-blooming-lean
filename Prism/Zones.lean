module

public import Prism.HingeGlue
public import Prism.EdgeBox

/-! Locating a point of the flat drawing by its two coordinate intervals.
Strip ends have first been assigned to the adjacent cap. -/
@[expose] public noncomputable section
namespace Prism.Flat
open Set Poly

inductive Block where
  | center
  | top (i : Side)
  | leaf (b : Bool)
  | inner (i : Side)
  | outer (i : Side)

def block : Label → Block
  | .b _ _ => .center
  | .u i _ _ => .top i
  | .l i _ _ => .leaf i.1
  | .e i _ _ => .inner i
  | .f i _ _ => .outer i

def zone (h x : ℝ) : ℕ :=
  if x < 0 then if x ≤ -h then 0 else 1
  else if x ≤ 1 then 2 else if 1+h ≤ x then 4 else 3

def key (h : ℝ) (P : Pt) := (zone h P.X, zone h P.Y)

def code (i : Side) (a b : ℕ) :=
  if i.1 then (if i.2 then (4-a,4-b) else (4-b,4-a))
  else if i.2 then (a,b) else (b,a)

def address : Block → ℕ × ℕ
  | .center => (2,2)
  | .top i => code i 0 2
  | .leaf b => code (b,false) 0 0
  | .inner i => code i 1 2
  | .outer i => code i 0 1

def decode : ℕ × ℕ → Block
  | (0,2) => .top (false,true)
  | (2,0) => .top (false,false)
  | (4,2) => .top (true,true)
  | (2,4) => .top (true,false)
  | (0,0) => .leaf false
  | (4,4) => .leaf true
  | (1,2) => .inner (false,true)
  | (2,1) => .inner (false,false)
  | (3,2) => .inner (true,true)
  | (2,3) => .inner (true,false)
  | (0,1) => .outer (false,true)
  | (1,0) => .outer (false,false)
  | (4,3) => .outer (true,true)
  | (3,4) => .outer (true,false)
  | _ => .center

theorem readBlock (b : Block) : decode (address b) = b := by
  cases b with
  | center => rfl
  | leaf b => cases b <;> rfl
  | top i | inner i | outer i =>
    obtain ⟨x,y⟩ := i; cases x <;> cases y <;> rfl

variable {h x y d : ℝ}

def addr (h x : ℝ) (n : ℕ) : Prop := zone h x = n ∧ zone h (1-x) = 4-n

theorem center (h : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : addr h x 2 := by
  have hx' : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  simp [addr,zone,hx.1.not_gt,hx.2,hx'.1.not_gt,hx'.2]

theorem insideGap (hd : 0 < d ∧ d < h) : addr h (-d) 1 := by
  obtain ⟨hd,h'⟩ := hd
  norm_num [addr,zone,show -d < 0 by linarith,show ¬ -d ≤ -h by linarith,
    show ¬ 1 - -d < 0 by linarith,show ¬ 1 - -d ≤ 1 by linarith,show ¬ 1+h ≤ 1 - -d by linarith]
  split_ifs <;> first | rfl | linarith

theorem beyond (hh : 0 < h) (hx : 0 ≤ x) : addr h (-h-x) 0 := by
  unfold addr zone; split_ifs <;> first | decide | exfalso; linarith

theorem keyG (i : Side) {a b : ℕ} (hx : addr h x a) (hy : addr h y b) :
    key h (local3 i (x,y,0)) = code i a b := by
  obtain ⟨c,d⟩ := i
  cases c <;> cases d <;> simp [key,local3,G,Pt.X,Pt.Y,code,hx.1,hx.2,hy.1,hy.2]

theorem unbox {i : Side} (hb : gridBox (G i x y)) :
    x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp only [G,gridBox,mem_Icc,ite_true,ite_false,Bool.false_eq_true] at *
  all_goals rcases hb with ⟨h₁,h₂,h₃,h₄⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem positions (i : Side) (x y h : ℝ) :
    place (spread h) (.u i x y) = local3 i (-h-x,y,0) ∧
    place (spread h) (.l i x y) = local3 i (-h-x,-h-y,0) ∧
    place (spread h) (.e i x y) = local3 i (-x,y,0) ∧
    place (spread h) (.f i x y) = local3 i (-h-x,-y,0) := by
  simp [place,spread,finalPose,Plane.atXY,Pt.X,Pt.Y,Pt.Z,sub_eq_add_neg]

theorem lookup (hh : 0 < h) {z : Label} (hz : z ∈ sheet h) (hn : normal h z) :
    key h (place (spread h) z) = address (block z) := by
  cases z with
  | b x y =>
    obtain ⟨x1,x2,y1,y2⟩ := panel_gridBox root_face (z := (x,y)) hz
    exact Prod.ext (center h (x := x) ⟨x1,x2⟩).1 (center h (x := y) ⟨y1,y2⟩).1
  | u i x y =>
    obtain ⟨hx,hy⟩ := unbox (i := i) (x := x) (y := y) (panel_gridBox (upper_face i) hz)
    rw [(positions i x y h).1]
    exact keyG i (beyond hh hx.1) (center h hy)
  | l i x y =>
    obtain ⟨hx,hy⟩ := unbox (i := i) (x := x) (y := y) (panel_gridBox (leaf_face i) hz)
    rw [(positions i x y h).2.1]
    have e : code i 0 0 = address (block (.l i x y)) := by
      obtain ⟨a,b⟩ := i; cases a <;> cases b <;> rfl
    exact (keyG i (beyond hh hx.1) (beyond hh hy.1)).trans e
  | e i d y =>
    change d ∈ Icc 0 h ∧ eIncl (mate i) y at hz
    rw [(positions i d y h).2.2.1]
    have hy := (rim_partition (mate i) y).1.mp (.inl hz.2)
    exact keyG i (insideGap hn) (center h hy)
  | f i x d =>
    change fIncl i x ∧ d ∈ Icc 0 h at hz
    rw [(positions i x d h).2.2.2]
    have hx := (rim_partition i x).1.mp (.inr hz.1)
    exact keyG i (beyond hh hx.1) (insideGap hn)

end Prism.Flat
