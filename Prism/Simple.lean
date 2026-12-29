module

public import Prism.Rim

/-!
Geometric predicates for the polygon certificate. Nonincident segments
must have strictly separated projections on at least one coordinate axis.
For adjacent segments we require a weak separating axis through the
common endpoint with one of the two opposite ends strictly separated.
-/

@[expose] public noncomputable section
namespace Prism.Poly

def before (a b c d : ℕ) : Bool := a < c && a < d && b < c && b < d

def apart (e f : Segment) : Bool :=
  before e.1.1 e.2.1 f.1.1 f.2.1 || before f.1.1 f.2.1 e.1.1 e.2.1 ||
  before e.1.2 e.2.2 f.1.2 f.2.2 || before f.1.2 f.2.2 e.1.2 e.2.2

def between (a b c : ℕ) : Bool :=
  (a < b && b ≤ c) || (a ≤ b && b < c) || (c < b && b ≤ a) || (c ≤ b && b < a)

def joinOK (e f : Segment) : Bool :=
  e.2 == f.1 && (between e.1.1 e.2.1 f.2.1 || between e.1.2 e.2.2 f.2.2)

def tidy (e f : Segment) : Bool := apart e f || joinOK e f || joinOK f e

def checkPairs : List Segment → Bool
  | [] => true
  | e :: es => es.all (tidy e) && checkPairs es

def disjointChains (p q : Polygon) : Bool :=
  (chain p).all fun e => (chain q).all (apart e)

def interiorVertex (a : Vertex) : Bool :=
  0 < a.1 && a.1 < scale && 0 < a.2 && a.2 < scale

def inGrid (a : Vertex) : Bool := a.1 ≤ scale && a.2 ≤ scale

def arcCert (p : Polygon) (a b : Vertex) : Bool :=
  p.head? == some a && p.getLast? == some b && 3 ≤ p.length &&
  p.all inGrid && p.all (fun v => v == a || v == b || interiorVertex v) &&
  (chain p).all (fun e => interiorVertex e.1 || interiorVertex e.2) &&
  decide p.Nodup && checkPairs (chain p)

def faceCert (p : Polygon) : Bool :=
  3 ≤ p.length && p.all inGrid && decide p.Nodup && checkPairs (edgeList p)

theorem val_lt {a b : ℕ} (h : a < b) : val a < val b := by
  unfold val
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by unfold scale; positivity)

private def interval (a b x : ℝ) : Prop := min a b ≤ x ∧ x ≤ max a b

private theorem lin_range {a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interval a b ((1-t)*a+t*b) := by
  rcases le_total a b with h|h
  · rw [interval,min_eq_left h,max_eq_right h]
    constructor <;> nlinarith
  · rw [interval,min_eq_right h,max_eq_left h]
    constructor <;> nlinarith

private theorem bounds {e : Segment} {z : plane} (h : onEdge e z) :
    interval (val e.1.1) (val e.2.1) z.1 ∧ interval (val e.1.2) (val e.2.2) z.2 := by
  obtain ⟨t,ht,ht',rfl⟩ := h
  exact ⟨lin_range ht ht',lin_range ht ht'⟩

private theorem not_before {a b c d : ℕ} {u : ℝ}
    (h : before a b c d = true) (h1 : interval (val a) (val b) u)
    (h2 : interval (val c) (val d) u) : False := by
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hac,had⟩,hbc⟩,hbd⟩ := h
  exact (max_lt_iff.mpr ⟨lt_min (val_lt hac) (val_lt had),lt_min (val_lt hbc) (val_lt hbd)⟩).not_ge
    (h2.1.trans h1.2)

theorem apart_disjoint {e f : Segment} (h : apart e f = true)
    {z : plane} (he : onEdge e z) (hf : onEdge f z) : False := by
  simp only [apart, Bool.or_eq_true] at h
  obtain ⟨a,b⟩ := bounds he
  obtain ⟨c,d⟩ := bounds hf
  rcases h with ((h|h)|h)|h
  · exact not_before h a c
  · exact not_before h c a
  · exact not_before h b d
  · exact not_before h d b

private theorem aff_join {a b c : ℕ} (h : between a b c = true)
    {t u : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (_hu' : u ≤ 1)
    (eq : (1-t)*val a+t*val b = (1-u)*val b+u*val c) : t = 1 ∨ u = 0 := by
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra! hne
  have hT := sub_pos.mpr (lt_of_le_of_ne ht' hne.1)
  have hU := lt_of_le_of_ne hu (Ne.symm hne.2)
  rcases h with ((⟨h,k⟩|⟨h,k⟩)|⟨h,k⟩)|⟨h,k⟩
  · linarith only [eq, mul_lt_mul_of_pos_left (val_lt h) hT, mul_le_mul_of_nonneg_left (val_mono k) hu]
  · linarith only [eq, mul_le_mul_of_nonneg_left (val_mono h) hT.le, mul_lt_mul_of_pos_left (val_lt k) hU]
  · linarith only [eq, mul_le_mul_of_nonneg_left (val_mono k) hT.le, mul_lt_mul_of_pos_left (val_lt h) hU]
  · linarith only [eq, mul_lt_mul_of_pos_left (val_lt k) hT, mul_le_mul_of_nonneg_left (val_mono h) hu]

theorem joinOnly {e f : Segment} (h : joinOK e f = true)
    {z : plane} (he : onEdge e z) (hf : onEdge f z) :
    e.2 = f.1 ∧ z = point e.2 := by
  simp only [joinOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨t,ht,ht',he⟩ := he
  obtain ⟨u,hu,hu',hf⟩ := hf
  rw [← h.1] at hf
  have htu : t = 1 ∨ u = 0 := by
    rcases h.2 with hx|hy
    · exact aff_join hx ht ht' hu hu' (congrArg Prod.fst (he.symm.trans hf))
    · exact aff_join hy ht ht' hu hu' (congrArg Prod.snd (he.symm.trans hf))
  refine ⟨h.1, ?_⟩
  rcases htu with rfl|rfl
  · simpa [point] using he
  · simpa [point] using hf

def simple (es : List Segment) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, ∀ z, onEdge e z → onEdge f z →
    e = f ∨ (e.2 = f.1 ∧ z = point e.2) ∨ (f.2 = e.1 ∧ z = point f.2)

theorem simple_of_check {es : List Segment} (h : checkPairs es = true) : simple es := by
  induction es with
  | nil => simp [simple]
  | cons g gs ih =>
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true] at h
    intro e he f hf z h1 h2
    rcases List.mem_cons.mp he with rfl|hed <;> rcases List.mem_cons.mp hf with rfl|hf
    · exact Or.inl rfl
    · have h' := h.1 f hf
      simp only [tidy,Bool.or_eq_true] at h'
      rcases h' with (k|k)|k
      · exact (apart_disjoint k h1 h2).elim
      · exact Or.inr (Or.inl (joinOnly k h1 h2))
      · exact Or.inr (Or.inr (joinOnly k h2 h1))
    · have h' := h.1 e hed
      simp only [tidy,Bool.or_eq_true] at h'
      rcases h' with (k|k)|k
      · exact (apart_disjoint k h2 h1).elim
      · exact Or.inr (Or.inr (joinOnly k h2 h1))
      · exact Or.inr (Or.inl (joinOnly k h1 h2))
    · exact ih h.2 e hed f hf z h1 h2

def support (p : Polygon) := {z : plane | ∃ e ∈ chain p, onEdge e z}

theorem disjoint_of_check {p q : Polygon} (h : disjointChains p q = true) :
    Disjoint (support p) (support q) := by
  simp only [disjointChains, List.all_eq_true] at h
  rw [Set.disjoint_left]
  rintro z ⟨e,he,hz⟩ ⟨f,hf,hw⟩
  exact apart_disjoint (h e he f hf) hz hw



def gridBox (z : plane) : Prop := 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1

theorem point_in_grid {a : Vertex} (h : inGrid a = true) : gridBox (point a) := by
  simp only [inGrid, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : val scale = 1 := by norm_num [val,scale]
  refine ⟨?_,(val_mono h.1).trans he.le,?_,(val_mono h.2).trans he.le⟩ <;>
    simp only [point,val] <;> positivity

theorem point_interior {a : Vertex} (h : interiorVertex a = true) : square (point a) := by
  simp only [interiorVertex, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : val scale = 1 := by norm_num [val,scale]
  have hw : val 0 = 0 := by norm_num [val]
  exact ⟨hw.symm.trans_lt (val_lt h.1.1.1), (val_lt h.1.1.2).trans_eq he,
    hw.symm.trans_lt (val_lt h.1.2), (val_lt h.2).trans_eq he⟩

private theorem interior_aff {a b t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (ht : 0 < t) (ht' : t < 1)
    (h : (0 < a ∧ a < 1) ∨ (0 < b ∧ b < 1)) :
    0 < (1-t)*a+t*b ∧ (1-t)*a+t*b < 1 := by
  have hu := sub_pos.mpr ht'
  rcases h with h|h
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos hu h.1) (mul_nonneg ht.le hb.1),
      by linarith only [mul_lt_mul_of_pos_left h.2 hu, mul_le_mul_of_nonneg_left hb.2 ht.le]⟩
  · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hu.le ha.1) (mul_pos ht h.1),
      by linarith only [mul_le_mul_of_nonneg_left ha.2 hu.le, mul_lt_mul_of_pos_left h.2 ht]⟩

private theorem open_step {a b : Vertex} (ha : gridBox (point a)) (hb : gridBox (point b))
    (h : square (point a) ∨ square (point b)) (z : plane) (hz : onEdge (a,b) z) :
    z = point a ∨ z = point b ∨ square z := by
  obtain ⟨t,ht,ht',hz⟩ := hz
  rcases ht.eq_or_lt with h0|ht
  · left; simpa [point, ← h0] using hz
  rcases ht'.eq_or_lt with h1|ht'
  · right; left; simpa [point, h1] using hz
  have hx := interior_aff ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ ht ht'
    (h.imp (fun g => ⟨g.1,g.2.1⟩) (fun g => ⟨g.1,g.2.1⟩))
  have hy := interior_aff ha.2.2 hb.2.2 ht ht' (h.imp (fun g => g.2.2) (fun g => g.2.2))
  rw [hz]
  exact Or.inr (Or.inr ⟨hx.1,hx.2,hy⟩)

/-- The vertices, including both endpoints, are distinct. All meetings
of different segments are the shared vertex between consecutive segments. -/
structure ProperArc (p : Polygon) (a b : Vertex) : Prop where
  start : p.head? = some a
  finish : p.getLast? = some b
  length : 3 ≤ p.length
  nodup : p.Nodup
  regular : simple (chain p)
  interior : ∀ z ∈ support p, z = point a ∨ z = point b ∨ square z

theorem proper_of_cert {p : Polygon} {a b : Vertex} (h : arcCert p a b = true) :
    ProperArc p a b := by
  simp only [arcCert,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,hf⟩,hl⟩,hg⟩,hv⟩,hi⟩,hn⟩,hc⟩ := h
  refine ⟨hs,hf,hl,hn,simple_of_check hc,?_⟩
  rintro z ⟨⟨u,v⟩,huv,hz⟩
  have hu := (List.of_mem_zip huv).1
  have hvm := List.mem_of_mem_tail (List.of_mem_zip huv).2
  have ve (j : Vertex) (hj : j ∈ p) : point j = point a ∨ point j = point b ∨ square (point j) := by
    rcases hv j hj with (rfl|rfl)|hi'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (point_interior hi'))
  have oi := (hi _ huv).imp point_interior point_interior
  rcases open_step (point_in_grid (hg u hu)) (point_in_grid (hg v hvm)) oi z hz with rfl|rfl|hint
  · exact ve u hu
  · exact ve v hvm
  · exact Or.inr (Or.inr hint)

structure ProperFace (p : Polygon) : Prop where
  length : 3 ≤ p.length
  vertices : ∀ v ∈ p, gridBox (point v)
  nodup : p.Nodup
  regular : simple (edgeList p)

theorem face_of_cert {p : Polygon} (h : faceCert p = true) : ProperFace p := by
  simp only [faceCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, fun _ hv => point_in_grid (h.1.1.2 _ hv), h.1.2, simple_of_check h.2⟩

end Prism.Poly
