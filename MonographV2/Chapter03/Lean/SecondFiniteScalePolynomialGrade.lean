import SecondGradeDivision
import SecondFiniteScalePolynomialResidue
import Mathlib.Algebra.DualNumber

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 700000
variable {D E:Type} [CommRing D] [CommRing E]

/-- Formal second direction with a genuine polynomial scale parameter.
First odd parity is already square-zero; second odd parity carries X.
Thus monic division of the original graded low program preserves the
necessary direction divisibility before any residue is taken. -/
def finiteScaleColor (j:ℕ) (z:DualNumber D[X]):Prop:=
  match j%4 with
  | 0 => z.snd=0 ∧ True
  | 1 => z.fst=0 ∧ True
  | 2 => z.snd=0 ∧ X∣z.fst
  | _ => z.fst=0 ∧ X∣z.snd

private theorem mod4_cases (j:ℕ):j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
@[local simp] private theorem fst_mul (x y:DualNumber D[X]):(x*y).fst=x.fst*y.fst:=rfl
@[local simp] private theorem snd_mul (x y:DualNumber D[X]):(x*y).snd=x.fst*y.snd+x.snd*y.fst:=rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
def finiteScaleGrade : Grade (DualNumber D[X]) where
  pure:=finiteScaleColor
  zero j:=by rcases mod4_cases j with h|h|h|h <;> simp [finiteScaleColor,h]
  one:=by simp [finiteScaleColor]
  add {j x y} hx hy:=by
    rcases mod4_cases j with h|h|h|h <;> simp only [finiteScaleColor,h] at hx hy ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩ <;> rcases hy with ⟨hy0,hyv⟩
    all_goals
      constructor
      · simp [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,hx0,hy0]
      · first | trivial | exact dvd_add hxv hyv
  neg {j x} hx:=by
    rcases mod4_cases j with h|h|h|h <;> simp only [finiteScaleColor,h] at hx ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩
    all_goals
      constructor
      · simp [TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg,hx0]
      · first | trivial | exact dvd_neg.mpr hxv
  mul {i j x y} hx hy:=by
    rcases mod4_cases i with hi|hi|hi|hi <;> rcases mod4_cases j with hj|hj|hj|hj
    all_goals
      simp only [finiteScaleColor,hi,hj] at hx hy
      rw [finiteScaleColor,Nat.add_mod i j 4,hi,hj]
      rcases hx with ⟨hx0,hxv⟩
      rcases hy with ⟨hy0,hyv⟩
      constructor
      · simp [fst_mul,snd_mul,hx0,hy0]
      · simp (config := {failIfUnchanged:=false}) only
          [fst_mul,snd_mul,hx0,hy0,zero_mul,mul_zero,zero_add,add_zero]
        all_goals first
          | trivial
          | exact dvd_zero _
          | exact dvd_mul_of_dvd_left hxv _
          | exact dvd_mul_of_dvd_left hyv _
          | exact dvd_mul_of_dvd_right hxv _
          | exact dvd_mul_of_dvd_right hyv _
  period {i j x} h hx:=by simpa only [finiteScaleColor,←h] using hx

/-- Actual first-direction scaling (a ring map because its odd square is
zero), combined with any coefficient map, e.g. evaluation at the true A. -/
def finiteDualScaleMap (φ:D→+*E) (b:E):DualNumber D→+*DualNumber E where
  toFun z:=⟨φ z.fst,b*φ z.snd⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' x y:=by
    ext
    · change φ (x.fst+y.fst)=φ x.fst+φ y.fst
      exact map_add _ _ _
    · change b*φ (x.snd+y.snd)=b*φ x.snd+b*φ y.snd
      rw [map_add,mul_add]
  map_mul' x y:=by
    ext
    · change φ (x.fst*y.fst)=φ x.fst*φ y.fst
      exact map_mul _ _ _
    · change b*φ (x.fst*y.snd+x.snd*y.fst)=φ x.fst*(b*φ y.snd)+(b*φ x.snd)*φ y.fst
      rw [map_add,map_mul,map_mul]
      ring

/-- Actual two coefficients at the scale parameter's origin. This ring map
is precisely evaluation in a second dual number, not a guessed truncation. -/
def finiteScaleJet (ρ:D→+*E):D[X]→+*DualNumber E where
  toFun p:=⟨ρ (p.coeff 0),ρ (p.coeff 1)⟩
  map_zero':=by ext <;> simp
  map_one':=by
    ext
    · change ρ ((1:D[X]).coeff 0)=1
      simp
    · change ρ ((1:D[X]).coeff 1)=0
      rw [coeff_one,ite_eq_right (by decide),map_zero]
  map_add' p q:=by
    ext
    · change ρ ((p+q).coeff 0)=ρ (p.coeff 0)+ρ (q.coeff 0)
      rw [coeff_add,map_add]
    · change ρ ((p+q).coeff 1)=ρ (p.coeff 1)+ρ (q.coeff 1)
      rw [coeff_add,map_add]
  map_mul' p q:=by
    ext
    · change ρ ((p*q).coeff 0)=ρ (p.coeff 0)*ρ (q.coeff 0)
      simp [coeff_mul]
    · change ρ ((p*q).coeff 1)=ρ (p.coeff 0)*ρ (q.coeff 1)+ρ (p.coeff 1)*ρ (q.coeff 0)
      rw [coeff_mul,show Finset.antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
      simp

#print axioms finiteScaleGrade
#print axioms finiteDualScaleMap
#print axioms finiteScaleJet
end
end MultiplicationBudget.BReflection.Semilinear
