module

public import Prism.Public
public import Prism.Sheet
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section
namespace Prism.Oma
open Set OMA.S_wp_connellys_blooming_conjecture

def p2 : (ℝ × ℝ) ≃L[ℝ] Paper :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 ![z.1,z.2]
      invFun := fun p => (p 0,p 1)
      left_inv := fun _ => rfl
      right_inv := by intro x; ext i; fin_cases i <;> rfl
      map_add' := by intros x y; ext i; fin_cases i <;> rfl
      map_smul' := by intros r x; ext i; fin_cases i <;> rfl }

def p3 : Pt ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 ![z.1,z.2.1,z.2.2]
      invFun := fun p => (p 0,p 1,p 2)
      left_inv := fun _ => rfl
      right_inv := by intro x; ext i; fin_cases i <;> rfl
      map_add' := by intros x y; ext i; fin_cases i <;> rfl
      map_smul' := by intros r x; ext i; fin_cases i <;> rfl }

def body (h : ℝ) : Set Space := p3 '' Solid.box h
def flatLabel (h : ℝ) (a : Label) : Paper :=
  p2 ((place (spread h) a).X,(place (spread h) a).Y)
def foldedLabel (h : ℝ) (a : Label) : Space := p3 (place (origin h) a)
def domain (h : ℝ) : Set Paper := flatLabel h '' sheet h
def flat (x : Paper) : Space := p3 (x 0,x 1,0)

end Prism.Oma
