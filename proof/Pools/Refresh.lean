module

public import Pools.Resilience

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J : Type} [DecidableEq J] {T : J → Type}

def swapAt (j : J) (q : ((i : J) → T i) × T j) :=
  (Function.update q.1 j q.2,q.1 j)

lemma swap_twice (j : J) : Function.Involutive (swapAt (T := T) j) := by
  rintro ⟨x,y⟩
  simp only [swapAt,Function.update_self,Function.update_idem,Function.update_eq_self]

variable [Fintype J] [∀ i, Fintype (T i)]

lemma refresh_one (j : J) [Nonempty (T j)] (f : ((i : J) → T i) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y : T j, f (Function.update x j y) := by
  let e := (swap_twice (T := T) j).toPerm
  let g := fun q : ((i : J) → T i) × T j => f q.1
  have eq := Fintype.expect_equiv e (fun q => g (e q)) g (fun _ => rfl)
  rw [avg_prod,avg_prod] at eq
  have same (x : (i : J) → T i) : (𝔼 y : T j, g (x,y)) = f x :=
    Fintype.expect_const (ι := T j) (f x)
  simp_rw [same] at eq
  exact eq.symm

lemma coordinate_mean (j : J) [∀ i, Nonempty (T i)] (f : T j → ℝ) :
    (𝔼 x : (i : J) → T i, f (x j)) = 𝔼 y, f y := by
  rw [refresh_one (T := T) j (fun x => f (x j))]
  simp only [Function.update_self]
  exact Fintype.expect_const _

end
end MultiplicationBudget.Pools
