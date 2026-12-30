import KSFinalIdentify
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.Polynomial.Roots

namespace KSFinal
noncomputable section

open Polynomial

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

/-- Turn the actual product filter into an ordinary polynomial. -/
def filterPoly (l : List K) : Polynomial K := (l.map fun b => Polynomial.X - C b).prod

theorem run_as_polynomial (T : Module.End K X) (l : List K) :
    aeval T (filterPoly l) = filterRun T l := by
  induction l with
  | nil => simp [filterPoly,filterRun]
  | cons a l ih =>
    change aeval T ((Polynomial.X-C a) * filterPoly l) = (T-a • 1) * filterRun T l
    rw [map_mul, map_sub,aeval_X,aeval_C, Algebra.algebraMap_eq_smul_one,ih]

theorem filter_degree (l : List K) : (filterPoly l).natDegree = l.length := by
  induction l with
  | nil => simp [filterPoly]
  | cons a l ih =>
    have hn : filterPoly l ≠ 0 := by
      unfold filterPoly
      exact List.prod_ne_zero (by
        intro h
        obtain ⟨b,_,hb⟩ := List.mem_map.mp h
        exact X_sub_C_ne_zero b hb)
    change ((Polynomial.X-C a) * filterPoly l).natDegree = _
    rw [natDegree_mul (X_sub_C_ne_zero a) hn,natDegree_X_sub_C,ih,List.length_cons,add_comm]

/-- Sharpness certificate. Each forced zero consumes one degree. The initial
    mask H is available for free. -/
theorem degree_lower {J : Type*} [Fintype J]
    (T H P : Module.End K X) (hP : P ≠ 0) (μ : J → K) (hi : Function.Injective μ)
    (hx : ∀ j, ∃ x : X, x ≠ 0 ∧ H x = x ∧ T x = μ j • x ∧ P x = 0)
    (p : Polynomial K) (hp : aeval T p * H = P) :
    Fintype.card J ≤ p.natDegree := by
  by_contra h
  have hz : ∀ j, p.eval (μ j) = 0 := by
    intro j
    obtain ⟨x,hne,hh,ht,hpx⟩ := hx j
    have he := DFunLike.congr_fun hp x
    change aeval T p (H x) = P x at he
    rw [hh,hpx,Module.End.aeval_apply_of_mem_apply_eq_smul ht] at he
    exact (smul_eq_zero.mp he).resolve_right hne
  have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi hz
    (Nat.lt_of_not_ge h)
  rw [hp0,map_zero,zero_mul] at hp
  exact hP hp.symm

theorem signLevel_injective [CharZero K] (d : ℕ) :
    Function.Injective (fun i : Fin (d+1) => signLevel K d i.val) := by
  intro a b h
  unfold signLevel at h
  apply Fin.ext
  exact Nat.cast_injective (R := K)
    (mul_left_cancel₀ (show (4:K) ≠ 0 by norm_num) (sub_left_inj.mp h))

end
end KSFinal
