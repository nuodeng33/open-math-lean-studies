module

public import LogRank.GridStep

/-! Products of finite uniform spaces and tuples sampled with
replacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

omit [Nonempty X] [Nonempty Y] in
theorem avg_equiv (E : X ≃ Y) (g : X → ℝ) (h : Y → ℝ)
    (e : ∀ x, g x = h (E x)) : avg g = avg h := by
  rw [avg,avg,Fintype.sum_equiv E g h e,Fintype.card_congr E]

omit [Nonempty X] [Nonempty Y] in
theorem avg_prod (g : X × Y → ℝ) :
    avg g = avg (fun x => avg (fun y => g (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc,mul_comm]

omit [Nonempty X] [Nonempty Y] in
theorem avg_comm (g : X → Y → ℝ) :
    avg (fun x => avg (g x)) = avg (fun y => avg fun x => g x y) := by
  rw [← avg_prod (fun z : X × Y => g z.1 z.2),← avg_prod (fun z : Y × X => g z.2 z.1)]
  exact avg_equiv (Equiv.prodComm _ _) _ _ (by intro i; rfl)

omit [Nonempty X] in
theorem avg_cons (g : (Fin (k+1) → X) → ℝ) :
    avg g = avg (fun a : Fin k → X => avg fun x => g (Fin.cons x a)) := by
  let E : X × (Fin k → X) ≃ (Fin (k+1) → X) := Fin.consEquiv (fun _ => X)
  have hh : avg (fun z : X × (Fin k → X) => g (Fin.cons z.1 z.2)) = avg g :=
    avg_equiv E _ _ (fun _ => rfl)
  rw [← hh,avg_prod]
  exact avg_comm (fun x a => g (Fin.cons x a))

omit [Nonempty X] in
open scoped Classical in
theorem avg_list (B : Finset X) (n : ℕ) :
    avg (fun x : Fin n → X => if ∀ i, x i ∈ B then (1:ℝ) else 0) = frac B ^ n := by
  classical
  have he : (B.card:ℝ) = ∑ x : X, if x ∈ B then (1:ℝ) else 0 := by
    simp
  have hc (x : Fin n → X) :
      (∏ i, if x i ∈ B then (1:ℝ) else 0) = if ∀ i, x i ∈ B then 1 else 0 := by
    split
    next h => simp [h]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  rw [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,frac,div_pow,he,Fintype.sum_pow]
  simp only [hc]

end LogRank.Grid
