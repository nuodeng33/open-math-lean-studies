import SlopeThreshold

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

variable {N : ℕ}

def pol (u : Fin N → K⟦X⟧) (i : ℕ) : Polynomial K :=
  ∑ j, Polynomial.C (coeff i (u j)) * Polynomial.X^j.val

theorem value (u : Fin N → K⟦X⟧) (i n : ℕ) :
    (pol u i).eval (n:K) = ∑ j, coeff i (u j)*(n:K)^j.val := by
  simp only [pol,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]

def activeShifts (u : Fin N → K⟦X⟧) := {i | ∃ n : ℕ, (pol u i).eval (n:K) ≠ 0}

theorem some_active [CharZero K] (u : Fin N → K⟦X⟧) (h : ∃ i, u i ≠ 0) :
    (activeShifts u).Nonempty := by
  obtain ⟨j,hj⟩ := h
  by_contra hn
  apply hj
  ext i
  have he : pol u i = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨n,rfl⟩
    change (pol u i).eval (n:K) = 0
    exact of_not_not fun h => hn ⟨i,n,h⟩
  have hv := congrArg (fun p : Polynomial K => p.coeff j.val) he
  simpa only [pol,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Fin.val_inj,sum_ite_eq,mem_univ,ite_true,Polynomial.coeff_zero,map_zero] using hv

theorem coefficients (u : Fin N → K⟦X⟧) (f : K⟦X⟧)
    (h : ∑ j, u j*euler^[j.val] f = 0) (n : ℕ) :
    ∑ i ∈ range (n+1), (pol u i).eval ((n-i:ℕ):K)*coeff (n-i) f = 0 := by
  have hh := congrArg (coeff n) h
  rw [map_sum,map_zero] at hh
  simp_rw [coeff_mul] at hh
  rw [sum_comm,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ∑ j, coeff a (u j) * coeff b (euler^[j.val] f)) n] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i _
  rw [value,sum_mul]
  exact sum_congr rfl fun j _ => by rw [iter_coeff,mul_assoc]

namespace OrderFn
variable (g : OrderFn K) {u : Fin N → K⟦X⟧}

theorem at_nat (x n : ℕ) : g.ge 0 ((x:K)^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => g.one.ge
  | succ n ih =>
    rw [pow_succ]
    exact g.times ih (g.const x)

theorem pol_reg (h : ∀ i, u i ∈ g.regular) (i n : ℕ) :
    g.ge 0 ((pol u i).eval (n:K)) := by
  rw [value]
  exact g.ge_sum fun j _ => g.times (h j i) (g.at_nat _ _)

end OrderFn

end PoleSequence
end
