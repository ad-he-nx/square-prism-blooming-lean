module

public import Prism.Material
public import Prism.EdgeBox
public import Prism.Validation
public import Prism.Hinges

/-! Coplanarity of a top plate with the root determines both of its
upper hinge directions. This condition makes no mention of the lower
plates and requires no prescribed location in the target plane. -/
@[expose] public noncomputable section
namespace Prism.Material
open Set Panel Prism.Frame

/-- A common affine plane containing the root and a specified top plate. -/
def Coplanar (h : ℝ) (f : Label → Pt) (i : Side) : Prop :=
  ∃ n : Pt, n ≠ 0 ∧ ∃ c : ℝ,
    (∀ x y, Plate.b.domain h x y → dot n (f (.b x y)) = c) ∧
    (∀ x y, (Plate.u i).domain h x y → dot n (f (.u i x y)) = c)

variable {h : ℝ} {f : Label → Pt} {i : Side}

private theorem polar (a b o : Pt) :
    dot (a-o) (b-o) = (dist2 a o + dist2 b o - dist2 a b)/2 := by
  simp only [dot,dist2,Pt.X,Pt.Y,Pt.Z,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem dot_image {g : Pt → Pt} (hd : ∀ a b, dist2 (g a) (g b) = dist2 a b)
    (n v : Pt) : dot (g n-g 0) (g v) = dot n v + dot (g n-g 0) (g 0) := by
  have hp := polar (g n) (g v) (g 0)
  rw [hd,hd,hd,← polar,sub_zero,sub_zero] at hp
  rw [← hp]
  simp only [dot,Pt.X,Pt.Y,Pt.Z,Prod.fst_sub,Prod.snd_sub]
  ring

theorem Coplanar.map (hc : Coplanar h f i) {g : Pt → Pt} (hi : Function.Injective g)
    (hd : ∀ a b, dist2 (g a) (g b) = dist2 a b) : Coplanar h (fun z => g (f z)) i := by
  obtain ⟨n,hn,c,hb,hu⟩ := hc
  refine ⟨g n-g 0,sub_ne_zero.mpr (hi.ne hn),c+dot (g n-g 0) (g 0),?_,?_⟩
  · intro x y hxy
    exact (dot_image hd _ _).trans (congrArg (· + _) (hb x y hxy))
  · intro x y hxy
    exact (dot_image hd _ _).trans (congrArg (· + _) (hu x y hxy))

theorem Coplanar.horizontal (hc : Coplanar h f i) (hh : 0 < h) (ha : Anchored h f)
    {x y : ℝ} (hxy : (Plate.u i).domain h x y) : (f (.u i x y)).Z = 0 := by
  obtain ⟨n,hn,c,hb,hu⟩ := hc
  have hroot (a b : ℝ) (hm : Plate.b.domain h a b) : n.X*a+n.Y*b=c := by
    have e := hb _ _ hm
    rw [ha a b hm] at e
    simpa only [base,dot,Pt.X,Pt.Y,Pt.Z,mul_zero,add_zero] using e
  let T := anchor hh .b
  have ho := hroot _ _ T.o_mem
  have hx : n.X=0 := by
    apply (mul_eq_zero.mp (show T.d*n.X=0 by linear_combination hroot _ _ T.x_mem - ho)).resolve_left T.nz
  have hy : n.Y=0 := by
    apply (mul_eq_zero.mp (show T.d*n.Y=0 by linear_combination hroot _ _ T.y_mem - ho)).resolve_left T.nz
  have hz : n.Z ≠ 0 := fun h => hn (Prod.ext hx (Prod.ext hy h))
  have he := hu x y hxy
  unfold dot at he
  rw [hx,hy,← ho,hx,hy] at he
  simpa only [zero_mul,add_zero,zero_add,mul_eq_zero,hz,false_or] using he

private theorem real_negative {A : Dir} (h : A.1^2+A.2^2=1) (ha : A ≠ (1,0))
    (hz : A.2=0) : A=(-1,0) := by
  have h₁ : A.1 ≠ 1 := fun e => ha (Prod.ext e hz)
  have he : (A.1-1)*(A.1+1)=0 := by rw [hz] at h; linear_combination h
  exact Prod.ext (eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h₁))) hz

theorem zero_directions {A B : Dir} (hd : DirectionOK A B) (ha : A.2=0) (hb : B.2=0) :
    A = (-1,0) ∧ B = (-1,0) := by
  have e := real_negative hd.strip hd.first ha
  have hn := hd.second
  rw [e] at hn
  simp only [neg_neg,neg_zero] at hn
  exact ⟨e,real_negative hd.cap hn hb⟩

theorem Coplanar.directions (hc : Coplanar h f i) (hh : 0 < h) (hl : h < width)
    (ha : Anchored h f) (hf : Pose h f) :
    (recover hh f i).A = (-1,0) ∧ (recover hh f i).B = (-1,0) := by
  let s := recover hh f
  have hr : rigid h s := hf.rigid hh ha
  have hd : FreeDir h (s i).A (s i).B := by
    simpa only [mateMate] using upperFree squarePatches hh hl hr (hf.clear hh ha) (mate i)
  have eq (x y : ℝ) (hxy : (Plate.u i).domain h x y) :
      (s i).B.2*x+h*(s i).A.2=0 := by
    have hm : place s (.u i x y) = f (.u i x y) := hf.agrees hh ha hxy
    have hz := hc.horizontal hh ha hxy
    rw [← hm,place,(Branch.form (hr i)).1] at hz
    exact hz
  let T := anchor hh (.u i)
  have ho := eq _ _ T.o_mem
  have hb : (s i).B.2=0 := by
    apply (mul_eq_zero.mp (show T.d*(s i).B.2=0 by
      linear_combination eq _ _ T.x_mem - ho)).resolve_left T.nz
  rw [hb,zero_mul,zero_add] at ho
  exact zero_directions hd.1 ((mul_eq_zero.mp ho).resolve_left hh.ne') hb

end Prism.Material

namespace Prism.Material
open Set

variable {h : ℝ} {f : ℝ → Label → Pt}

/-- A motion may start at any Euclidean copy of the folded surface. -/
theorem Motion.anchor (ht : Motion h f) (hh : 0 < h)
    (h₀ : Congruent h (f 0) (place (origin h))) :
    ∃ g : ℝ → Label → Pt, Motion h g ∧ (∀ t ∈ interval, Anchored h (g t)) ∧
      EqOn (g 0) (place (origin h)) (sheet h) ∧
      (∀ t ∈ interval, Congruent h (f t) (g t)) ∧
      ∀ t ∈ interval, ∀ i, Coplanar h (f t) i → Coplanar h (g t) i := by
  have a : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
  let g := fun t => Material.fixed hh (f t)
  have hg : Motion h g := ht.fixed hh
  have ha : ∀ t ∈ interval, Anchored h (g t) := fun t hm => (ht.pose t hm).anchored hh
  have e₀ : Congruent h (g 0) (place (origin h)) := h₀.fixed (ht.pose 0 a) hh
  have hv : ∀ t ∈ interval, Congruent h (f t) (g t) :=
    fun t hm _ _ _ _ => (Frame.dist ((ht.pose t hm).root_rigid hh) _ _).symm
  have he : ∀ t ∈ interval, ∀ i, Coplanar h (f t) i → Coplanar h (g t) i := by
    intro t hm i hi
    have hr := (ht.pose t hm).root_rigid hh
    exact hi.map (Frame.inj hr) (Frame.dist hr)
  rcases e₀.either hh (ha 0 a) (place_anchored h _) with e|e
  · exact ⟨g,hg,ha,e,hv,he⟩
  · exact ⟨fun t z => Material.mirror (g t z),hg.mirror,fun t hm => (ha t hm).mirror,e,
      fun t hm a hx b hy => (hv t hm a hx b hy).trans (mirror_dist _ _).symm,
      fun t hm i hi => (he t hm i hi).map mirror_inj mirror_dist⟩

theorem Motion.prefix (ht : Motion h f) {t : ℝ} (hm : t ∈ interval) :
    Motion h (fun u => f (u*t)) := by
  have hmap : MapsTo (fun u => u*t) interval interval :=
    fun _ hu => ⟨mul_nonneg hu.1 hm.1,(mul_le_of_le_one_left hm.1 hu.2).trans hm.2⟩
  exact ⟨fun z hz => (ht.cont z hz).comp (continuousOn_id.mul continuousOn_const) hmap,
    fun _ hu => ht.pose _ (hmap hu)⟩

def upperStep (hh : 0 < h) (g : Label → Pt) (i : Side) : Step :=
  encode h (recover hh g i).A (recover hh g i).B

theorem Motion.trajectory {g : ℝ → Label → Pt} (hg : Motion h g) (hh : 0 < h) (hl : h < width)
    (hs : h / width ≤ 0.00000000000001) (ha : ∀ t ∈ interval, Anchored h (g t))
    (hg₀ : EqOn (g 0) (place (origin h)) (sheet h))
    (he : ∃ b, ∀ j, cut ≤ (upperStep hh (g 1) (b,j)).t.u) :
    Nonempty (Trajectory squareTiles h (h/width)) := by
  let path := fun t => recover hh (g t)
  have hc : ∀ i, Branch.Moves (fun t => path t i) interval := hg.moves hh
  have h0 : path 0 = origin h := recover_eq hh hg₀
  have hp : ∀ t ∈ interval, rigid h (path t) ∧ Unobstructed squareTiles h (path t) :=
    fun t hm => ⟨(hg.pose t hm).rigid hh (ha t hm),(hg.pose t hm).clear hh (ha t hm)⟩
  have hu : ∀ i t, t ∈ interval → FreeDir h (path t i).A (path t i).B := by
    intro i t hm
    simpa only [mateMate] using upperFree squarePatches hh hl (hp t hm).1 (hp t hm).2 (mate i)
  have hv : ∀ i t, t ∈ interval → FreeDir h (path t i).J (path t i).K :=
    fun i t hm => lowerFree squarePatches hh hl (hp t hm).1 (hp t hm).2 i
  have ok : ∀ A B, FreeDir h A B → (encode h A B).OK (h/width) :=
    fun _ _ h' => act_ok (recover_legal h'.1) hh hl (by norm_num [width]) h'.2
  refine ⟨{
    upper := fun i t => encode h (path t i).A (path t i).B
    lower := fun i t => encode h (path t i).J (path t i).K
    uc := fun i => encode_cont (Branch.dirs (hc i)).1 (Branch.dirs (hc i)).2.1 (hu i)
    lc := fun i => encode_cont (Branch.dirs (hc i)).2.2.1 (Branch.dirs (hc i)).2.2.2 (hv i)
    initU := ?_
    initL := ?_
    finalU := he
    okU := fun i t hm => ok _ _ (hu i t hm)
    okL := fun i t hm => ok _ _ (hv i t hm)
    safe := ?_
    pos := hh
    small := hs }⟩
  · intro i; rw [h0]; exact initialEncode h
  · intro i; rw [h0,origin,(initialJ h).1,(initialJ h).2]; exact initialEncode h
  intro i a t hm
  have w := encodedPlaced (hp t hm).1 (fun j => hu j t hm) (fun j => hv j t hm)
  exact toSafe w hh (hp t hm).2 i a


open Panel Poly

private theorem close_bound {p : Step} (hp : p.OK Phase.eps) (hu : p.t.u < cut)
    (hh : 0 < h) (hl : h < width) {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    dist2 (up p x y) (x,y,h) < (1.01*S)^2 := by
  obtain ⟨hlc,huc,hls,hus⟩ := AngleTest.smallTurn hp.valid hu.le
  have hc : |p.c-1| ≤ 0.000000001 := by
    obtain ⟨a,b⟩ := abs_le.mp hp.hc
    have e := AngleTest.cosBounds.1
    unfold S Phase.eps at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : |p.s| ≤ 0.000010001 := by
    obtain ⟨a,b⟩ := abs_le.mp hp.hs
    unfold S Phase.eps at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ex : |p.c*x+p.x-x| ≤ 0.000000002 := by
    rw [show p.c*x+p.x-x = (p.c-1)*x+p.x by ring]
    exact (abs_add_le _ _).trans ((add_le_add (Phase.prod_bound hc hx) hp.hx).trans
      (by norm_num [Phase.eps]))
  have ez : |p.s*x+p.z-h| ≤ 0.000010002 := by
    have hm : |h| ≤ width := by rw [abs_of_pos hh]; exact hl.le
    exact (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add (Phase.prod_bound hs hx) hp.hz)) hm).trans
        (by norm_num [Phase.eps,width]))
  have x₂ := pow_le_pow_left₀ (abs_nonneg _) ex 2
  have z₂ := pow_le_pow_left₀ (abs_nonneg _) ez 2
  rw [sq_abs] at x₂ z₂
  change (p.c*x+p.x-x)^2+(y-y)^2+(p.s*x+p.z-h)^2 < _
  rw [sub_self]
  unfold S
  linarith only [x₂,z₂]

private theorem material_x {x y : ℝ} {i : Side} (hm : (Plate.u i).domain h x y) :
    |x| ≤ 1 := by
  have hg := panel_gridBox (upper_face i) (z:=G i x y) hm
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [gridBox,G,Bool.false_eq_true,ite_true,ite_false] at hg <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem upper_close {g : Label → Pt} (hh : 0 < h) (hl : h < width)
    (hs : h / width ≤ Phase.eps) (ha : Anchored h g) (hg : Pose h g)
    {i : Side} (hu : (upperStep hh g i).t.u < cut) :
    ¬ Coplanar h g i ∧ ∀ x y, (Plate.u i).domain h x y →
      dist2 (g (.u i x y)) (place (origin h) (.u i x y)) < (1.01*S)^2 := by
  have hm := hg.rigid hh ha
  have hd : FreeDir h (recover hh g i).A (recover hh g i).B := by
    simpa only [mateMate] using upperFree squarePatches hh hl hm (hg.clear hh ha) (mate i)
  constructor
  · intro hc
    obtain ⟨hA,hB⟩ := hc.directions hh hl ha hg
    unfold upperStep at hu
    rw [hA,hB,finalEncode] at hu
    unfold cut at hu
    linarith [AngleTest.cLo]
  · intro x y hxy
    have hp : (upperStep hh g i).OK Phase.eps :=
      (act_ok (recover_legal hd.1) hh hl (by norm_num [width]) hd.2).mono hs
    have h₁ : g (.u i x y) = local3 i (up (upperStep hh g i) x y) := by
      have he : place (recover hh g) (.u i x y) = g (.u i x y) := hg.agrees hh ha hxy
      rw [← he,place,(Branch.form (hm i)).1,upperStep,encoded _ hd.1]
      rfl
    have h₂ : place (origin h) (.u i x y) = local3 i (x,y,h) := by
      simp [place,origin,initial,Plane.atXY,Pt.X,Pt.Y,Pt.Z]
    rw [h₁,h₂,flip_dist]
    exact close_bound hp hu hh hl (material_x hxy) y

/-- After continuously fixing the root at its original position, every time
and every pair of top panels admit a member whose entire material remains
within 0.0000101 of its original location, yet is not coplanar with the root.
The member can depend on time. -/
theorem confinement :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      ∀ f : ℝ → Label → Pt, Motion h f → Congruent h (f 0) (place (origin h)) →
      ∃ g : ℝ → Label → Pt, Motion h g ∧ (∀ t ∈ interval, Anchored h (g t)) ∧
        EqOn (g 0) (place (origin h)) (sheet h) ∧ (∀ t ∈ interval, Congruent h (f t) (g t)) ∧
        ∀ t ∈ interval, ∀ b : Bool, ∃ j : Bool, ¬ Coplanar h (f t) (b,j) ∧
          ∀ x y, (Plate.u (b,j)).domain h x y →
            dist2 (g t (.u (b,j) x y)) (place (origin h) (.u (b,j) x y)) < (1.01*S)^2 := by
  obtain ⟨δ,hδ,contra⟩ := uniformObstruction squarePatches
  have hw : 0 < width := by norm_num [width]
  refine ⟨min width (min (δ*width) (0.00000000000001*width)),by positivity,?_⟩
  intro h hh hh' f ht hc
  obtain ⟨hl,hh''⟩ := lt_min_iff.mp hh'
  obtain ⟨he,hb'⟩ := lt_min_iff.mp hh''
  have hs : h/width ≤ Phase.eps := ((div_lt_iff₀ hw).mpr hb').le
  obtain ⟨g,hg,ha,h₀,hv,hp⟩ := ht.anchor hh hc
  refine ⟨g,hg,ha,h₀,hv,?_⟩
  intro t hm b
  have hw' : ∃ j, (upperStep hh (g t) (b,j)).t.u < cut := by
    by_contra! hbad
    have hmap : MapsTo (fun u => u*t) interval interval :=
      fun _ hu => ⟨mul_nonneg hu.1 hm.1,(mul_le_of_le_one_left hm.1 hu.2).trans hm.2⟩
    exact contra _ h ((div_lt_iff₀ hw).mpr he)
      ((hg.prefix hm).trajectory hh hl hs (fun _ hu => ha _ (hmap hu))
        (by simpa only [zero_mul] using h₀) ⟨b,by simpa only [one_mul] using hbad⟩)
  obtain ⟨j,hj⟩ := hw'
  obtain ⟨hn,hd⟩ := upper_close hh hl hs (ha _ hm) (hg.pose _ hm) hj
  exact ⟨j,fun e => hn (hp t hm _ e),hd⟩


/-- In particular, even one pair of upper plates cannot be brought into
the plane of the root simultaneously. -/
theorem obstruct_upper :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H →
      ∀ f : ℝ → Label → Pt, Motion h f → Congruent h (f 0) (place (origin h)) →
      ∀ t ∈ interval, ∀ b : Bool, ∃ j : Bool, ¬ Coplanar h (f t) (b,j) := by
  obtain ⟨H,hH,hm⟩ := confinement
  refine ⟨H,hH,?_⟩
  intro h hh hl f hf h₀ t ht b
  obtain ⟨g,_,_,_,_,hc⟩ := hm h hh hl f hf h₀
  obtain ⟨j,hj,_⟩ := hc t ht b
  exact ⟨j,hj⟩

end Prism.Material
