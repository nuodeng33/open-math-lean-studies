import PairsCoords

noncomputable section
namespace RootBudget
open Polynomial Finset
variable {L d n m k r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Polynomial ℂ} {p q u v : ℕ → Polynomial ℂ}

theorem jetZero (n : ℕ) (s : ℂ[X]) : Jet n s 0 0 := by
  intro i _
  simp

theorem jetAdd (hp : Jet n s p q) (hu : Jet n s u v) : Jet n s (p+u) (q+v) := by
  intro i hi
  simp only [Pi.add_apply,hp i hi,hu i hi,mul_add,sum_add_distrib]

theorem jetMul (c : ℂ) (hp : Jet n s p q) : Jet n s (c • p) (c • q) := by
  intro i hi
  simp only [Pi.smul_apply,hp i hi,smul_sum,mul_smul_comm]

theorem capZero (n m : ℕ) : Cap n m (0 : ℕ → ℂ[X]) := by
  intro i _
  simp

theorem capAdd (hp : Cap n m p) (hq : Cap n m q) : Cap n m (p+q) := by
  intro i hi
  exact (natDegree_add_le _ _).trans (max_le (hp i hi) (hq i hi))

theorem capMul (c : ℂ) (hp : Cap n m p) : Cap n m (c • p) := by
  intro i hi
  exact (natDegree_smul_le _ _).trans (hp i hi)

def stage (n : ℕ) (s : ℂ[X]) (m : ℕ) (e : Bool) (p : ℕ → ℂ[X]) :=
  Cap n m p ∧ ∃ q, Cap n m q ∧ if e then Jet n s q p else Jet n s p q

def feasible (n : ℕ) (s : ℂ[X]) (m : ℕ) (e : Bool) (L d : ℕ) :
    Submodule ℂ (Coef L d) where
  carrier := {y | stage n s m e (enc y)}
  zero_mem' := by
    change stage n s m e (enc (0 : Coef L d))
    rw [encZero]
    exact ⟨capZero _ _,0,capZero _ _,by cases e <;> exact jetZero _ _⟩
  add_mem' := by
    rintro a b ⟨ha,p,hp,he⟩ ⟨hb,q,hq,hf⟩
    change stage n s m e (enc (a+b))
    rw [encAdd]
    refine ⟨capAdd ha hb,p+q,capAdd hp hq,?_⟩
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he hf ⊢ <;> exact jetAdd he hf
  smul_mem' := by
    rintro c a ⟨ha,p,hp,he⟩
    change stage n s m e (enc (c • a))
    rw [encMul]
    refine ⟨capMul c ha,c • p,capMul c hp,?_⟩
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;> exact jetMul c he


end RootBudget
