module

public import Prism.Gate

@[expose] public noncomputable section
namespace Prism.Oma.Gate
open Set Poly Material

variable {g k : Gate} {h t : ℝ} {a b : Label} {z : plane}

theorem first_edge (g k : Gate) (h t : ℝ) (ht : t ∈ Icc k.lo k.hi) :
    (g.inTail (owner (label h k t)) ↔ g.inTail (owner (cap h k t))) ∨
      xy h (label h k t) ∈ g.bank h := by
  by_cases hn : k = g
  · subst k; exact .inr ⟨t,ht,rfl⟩
  have hc := cut g k hn
  cases k with
  | be _ | uf _ => exact .inl hc
  | eu _ | fl _ => exact .inl hc.symm

theorem crosses (g : Gate) (e : Glued h a b) :
    (g.inTail (owner a) ↔ g.inTail (owner b)) ∨ xy h a ∈ g.bank h := by
  induction e with
  | be i y hy => exact first_edge g (.be i) h y (((endsE _).2.1 y).mpr hy)
  | eu i y hy => exact first_edge g (.eu i) h y (((endsE _).2.1 y).mpr hy)
  | uf i x hx => exact first_edge g (.uf i) h x (((endsF _).2.1 x).mpr hx)
  | fl i x hx => exact first_edge g (.fl i) h x (((endsF _).2.1 x).mpr hx)
  | refl => exact .inl Iff.rfl
  | symm g' ih => exact ih.imp Iff.symm (fun h => xy_glued _ g' ▸ h)
  | trans g' _ ih ih' =>
    rcases ih with hf|hb
    · rcases ih' with he|hb
      · exact .inl (hf.trans he)
      exact .inr ((xy_glued _ g').symm ▸ hb)
    exact .inr hb

theorem across_tiles (g : Gate) (hh : 0 < h) {p q : Plate}
    (hp : g.inTail p) (hq : ¬g.inTail q)
    (hz : z ∈ tile h p) (hz' : z ∈ tile h q) : z ∈ g.bank h := by
  obtain ⟨x,hx,rfl,rfl⟩ := tile_label hz
  obtain ⟨y,hy,rfl,he⟩ := tile_label hz'
  exact (crosses g ((xy_exact hh hx hy).mp he.symm)).resolve_left fun e => hq (e.mp hp)

theorem pos_inj (g : Gate) (h : ℝ) : Function.Injective (g.pos h) := by
  intro t u e
  have hv : ∀ (p : Plate) (a b : plane),
      xy h (p.atXY a.1 a.2) = xy h (p.atXY b.1 b.2) → a = b := by
    intro p a b he
    rw [xy_at,xy_at] at he; exact (draw h p).injective he
  cases g with
  | be i => exact congrArg Prod.snd (hv (.e i) (0,t) (0,u) e)
  | eu i => exact congrArg Prod.snd (hv (.e i) (h,t) (h,u) e)
  | uf i => exact congrArg Prod.fst (hv (.f i) (t,0) (u,0) e)
  | fl i => exact congrArg Prod.fst (hv (.f i) (t,h) (u,h) e)

theorem different (hh : 0 < h) (hne : g ≠ k) : Disjoint (g.middle h) (k.middle h) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have eq := xy_inj hh (member hh hy) (member hh hx) he
  cases g <;> cases k <;> simp [label,hh.ne,hh.ne'] at eq hne <;> grind

theorem avoids_int (g : Gate) (hh : 0 < h) (p : Plate) :
    Disjoint (g.middle h) (interior (tile h p)) := by
  rw [Set.disjoint_left,tile,← Homeomorph.image_interior]
  rintro _ ⟨t,ht,rfl⟩ ⟨v,hv,he⟩
  have he' := xy_inj hh (region_inside hh p hv) (member hh ht) ((xy_at h p v).trans he)
  have hc : coord (label h g t) ∈ interior (region h (owner (label h g t))) := by
    rw [← he',label_coord,label_owner]; exact hv
  cases g with
  | be i => exact (lt_irrefl _) ((region_spec hh (.e i) 0 t).mp hc).1.1
  | eu i => exact (lt_irrefl _) ((region_spec hh (.e i) h t).mp hc).1.2
  | uf i => exact (lt_irrefl _) ((region_spec hh (.f i) t 0).mp hc).2.1
  | fl i => exact (lt_irrefl _) ((region_spec hh (.f i) t h).mp hc).2.2

theorem extend_middle (g : Gate) {B : Set plane} (hb : IsClosed B)
    (hs : g.middle h ⊆ B) : g.bank h ⊆ B := by
  have ht := closure_minimal (image_subset_iff.mp hs) (hb.preimage (g.pos_cont h))
  rw [closure_Ioo g.order.ne] at ht
  exact image_subset_iff.mpr ht

theorem low (g : Gate) (hh : 0 < h) : g.bank h ⊆ frontier (tile h g.below) := by
  apply extend_middle _ isClosed_frontier
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨subset_closure (contacts hh (Ioo_subset_Icc_self ht)).1,
    Set.disjoint_left.mp (avoids_int g hh _) ⟨_,ht,rfl⟩⟩

theorem high (g : Gate) (hh : 0 < h) : g.bank h ⊆ frontier (tile h g.above) := by
  apply extend_middle _ isClosed_frontier
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨subset_closure (contacts hh (Ioo_subset_Icc_self ht)).2,
    Set.disjoint_left.mp (avoids_int g hh _) ⟨_,ht,rfl⟩⟩

end Prism.Oma.Gate
