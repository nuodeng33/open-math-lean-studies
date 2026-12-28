module
public import StructureCompetition.Physical45.FiveReductionMatrix
public import Mathlib.Algebra.TrivSqZeroExt.Basic
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open RawPolynomial Marks45 Transition45 MvPolynomial
noncomputable section
abbrev Dual := TrivSqZeroExt K K
def seed (x : Input → K) (j i : Input) : Dual := (x i,if i=j then 1 else 0)

theorem dual_eval (x : Input→K) (j : Input) (f : MvPolynomial Input ℤ) :
 let d := eval₂ (Int.castRingHom Dual) (seed x j) f
 d.fst = eval₂ (Int.castRingHom K) x f ∧
 d.snd = eval₂ (Int.castRingHom K) x (pderiv j f) := by
 dsimp only
 induction f using MvPolynomial.induction_on with
 | C n => simp only [eval₂_C,pderiv_C,eval₂_zero,Int.coe_castRingHom,TrivSqZeroExt.fst_intCast,TrivSqZeroExt.snd_intCast,and_self]
 | add p q hp hq => simp [hp,hq]
 | mul_X p i hp =>
   obtain ⟨a,b⟩:=hp
   simp only [eval₂_mul,eval₂_X,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,a,b]
   refine ⟨rfl,?_⟩
   change eval₂ _ _ p*(if i=j then 1 else 0)+eval₂ _ _ (pderiv j p)*x i = _
   by_cases h:i=j
   · subst i;simp [mul_comm]
   · simp [h,pderiv_X_of_ne h,mul_comm]

def dualRow (x : Input→K) (j : Input) (n : ℕ) : Dual :=
 let d := seed x j
 main (fun i=>d (.shared i)) (fun i=>d (.left i)) (fun i=>d (.right i))
  (d .p) (d .q) (d .half) (d .target) n

theorem dual_row_correct (x : Input→K) (j : Input) (n : ℕ) :
 (dualRow x j n).snd=eval₂ (Int.castRingHom K) x (pderiv j (rowPoly n)) := by
 let ev := eval₂Hom (Int.castRingHom Dual) (seed x j)
 have h : ev (rowPoly n)=dualRow x j n := by
   unfold rowPoly dualRow
   rw [map_main]
   simp [ev,Function.comp_def]
 rw [←h]
 exact (dual_eval _ _ _).2

theorem jacobian_entry (a b c : K) (i j : Fin 39) :
 (dualRow (residueInputs a b c i) (colInput j) (address (slot i))).snd= Jmod a b c i j := dual_row_correct ..
#print axioms jacobian_entry
end
end StructureCompetition.Physical45.Radial.FiveReduction
