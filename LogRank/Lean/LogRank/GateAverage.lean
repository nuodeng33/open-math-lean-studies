module

public import LogRank.GateTree

/-! Finite product averages, including the two-coordinate averages
needed by the four-input gate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

variable {I Z : Type} [Fintype I] [Fintype Z]

theorem avg_pi [DecidableEq I] (f : I → Z → ℝ) :
    avg (fun z : I → Z => ∏ i, f i (z i)) = ∏ i, avg (f i) := by
  simp only [avg,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum f]

theorem avg_pair [DecidableEq I] [Nonempty Z] {i j : I} (he : i ≠ j) (f g : Z → ℝ) :
    avg (fun z : I → Z => f (z i) * g (z j)) = avg f * avg g := by
  let F (k : I) (x : Z) := (if i=k then f x else 1) * (if j=k then g x else 1)
  have hp (z : I → Z) : (∏ k, F k (z k)) = f (z i) * g (z j) := by
    simp only [F,prod_mul_distrib]
    rw [Fintype.prod_ite_eq i (fun k => f (z k)),Fintype.prod_ite_eq j (fun k => g (z k))]
  have hs k : avg (F k) =
      (if i=k then avg f else 1) * (if j=k then avg g else 1) := by
    by_cases hi : i=k
    · subst k
      simp [F,he.symm]
    by_cases hj : j=k
    · subst k
      simp [F,he]
    simp [F,hi,hj,avg_const]
  rw [show (fun z : I → Z => f (z i) * g (z j)) = fun z => ∏ k, F k (z k) from
    funext fun z => (hp z).symm,avg_pi F]
  simp only [hs,prod_mul_distrib]
  rw [Fintype.prod_ite_eq i (fun _ => avg f),Fintype.prod_ite_eq j (fun _ => avg g)]

theorem avg_mix (a b c d : Z → ℝ) :
    avg (fun z => mix (a z) (b z) (c z) (d z)) =
      (avg (fun z => a z*b z) + avg (fun z => b z*c z) +
        avg (fun z => c z*d z) - avg (fun z => d z*a z))/2 := by
  simp only [avg,mix,← sum_div,sum_sub_distrib,sum_add_distrib]
  ring

theorem avg_quad [Nonempty Z] (x : Fin 4 → Z → Bool) :
    avg (fun z : Fin 4 → Z => sign (gate (x 0 (z 0)) (x 1 (z 1)) (x 2 (z 2)) (x 3 (z 3)))) =
      mix (avg fun z => sign (x 0 z)) (avg fun z => sign (x 1 z))
        (avg fun z => sign (x 2 z)) (avg fun z => sign (x 3 z)) := by
  let u i z := sign (x i z)
  simp only [gate_sign]
  rw [avg_mix (fun z : Fin 4 → Z => u 0 (z 0)) (fun z => u 1 (z 1))
    (fun z => u 2 (z 2)) (fun z => u 3 (z 3))]
  rw [avg_pair (by decide : (0:Fin 4) ≠ 1) (u 0) (u 1),
    avg_pair (by decide : (1:Fin 4) ≠ 2) (u 1) (u 2),
    avg_pair (by decide : (2:Fin 4) ≠ 3) (u 2) (u 3),
    avg_pair (by decide : (3:Fin 4) ≠ 0) (u 3) (u 0)]
  rfl

end LogRank.FourTree
