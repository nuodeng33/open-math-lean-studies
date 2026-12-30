import KSFinalDyUniversal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Option

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}

abbrev Level (a : ℕ) := Option (Fin (a+1))

variable {a b : ℕ}

/-- None denotes the self-dual order-two sector, on which the
    determinant exponent is ignored. Some j means order 4·2^j. -/
def weight (a : ℕ) : Level a → ℤ[X]
  | none => 0
  | some j => ∑ r∈Finset.range (2^(a-j.val)), (X^(2^j.val))^r

def modulus (e : ℕ) : ℤ[X] := X^(2^e)-1

def upper (a : ℕ) : Level a := some (Fin.last a)

theorem top_weight (a : ℕ) : weight a (upper a)=1 := by simp [weight,upper]

theorem weight_mod (j : Fin (a+1)) : weight a (some j)*modulus j.val=modulus a := by
  have he : 2^j.val * 2^(a-j.val) = (2:ℕ)^a := by
    rw [← pow_add,show j.val+(a-j.val)=a by omega]
  rw [weight,modulus,geom_sum_mul,← pow_mul,he,modulus]

theorem weight_eval (j : Fin (a+1)) :
    (weight a (some j)).eval 1=2^(a-j.val) := by
  simp [weight,eval_finsetSum]

def value (T : Tree (Level a) d) :=
  ∑ j : Fin (a+1), (2:ℤ)^(a-j.val) * (T none (some j)).eval 1

theorem digit_formula (T : Tree (Level a) d) :
    (gather (weight a) T none).eval 1 = value T := by
  rw [gather_eval,charge,eval_finsetSum,Fintype.sum_option]
  have hn : weight a none=0 := rfl
  simp only [eval_mul,weight_eval,hn,eval_zero,zero_mul,zero_add,value]

def same (T U : Tree (Level a) d) :=
  ∀ i (j : Fin (a+1)), modulus j.val ∣ T i (some j) - U i (some j)

theorem gather_dvd {T U : Tree (Level a) d} (ht : same T U) (i : Mark d) :
    modulus a ∣ gather (weight a) (T-U) i := by
  rw [gather_eval,charge]
  apply Finset.dvd_sum
  intro j _
  cases j with
  | none => rw [weight,zero_mul];exact dvd_zero _
  | some j =>
    rw [← weight_mod j,Pi.sub_apply,Pi.sub_apply]
    exact mul_dvd_mul (dvd_refl _) (ht i j)

theorem same_legal {T U : Tree (Level a) d} (ht : same T U) (c : ℤ) (m : ℕ) :
    legal (weight a) (modulus a) 1 m c (T-U) := by
  rw [legal,familyScore]
  exact Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right
    (dvd_sub (gather_dvd ht _) (gather_dvd ht _)) _

theorem same_value {T U : Tree (Level a) d} (ht : same T U) : value T=value U := by
  have hh := gather_dvd ht none
  obtain ⟨p,hp⟩ := hh
  have he := congrArg (fun z : ℤ[X] => z.eval 1) hp
  change (gather (weight a) (T-U) none).eval 1 = (modulus a*p).eval 1 at he
  rw [map_sub,Pi.sub_apply,eval_sub,digit_formula,digit_formula] at he
  simpa [modulus,sub_eq_zero] using he

end Dyadic
end
end KSFinal
