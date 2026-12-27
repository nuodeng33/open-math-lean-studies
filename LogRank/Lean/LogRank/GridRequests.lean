module

public import LogRank.GridReindex

/-! A union bound over the positions, including the choice of
color. We count ordered injections and allow repetitions of the
labels themselves. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

def HasSquare {U V : Type} (f : U → V → Bool) (m : ℕ) : Prop :=
  ∃ (b : Bool) (l : Fin m ↪ U) (r : Fin m ↪ V), ∀ i j, f (l i) (r j) = b

abbrev Request (m N : ℕ) := Bool × (Fin m ↪ Fin N) × (Fin m ↪ Fin N)

theorem requests (m N : ℕ) :
    Fintype.card (Request m N) ≤ 2*(N^m*N^m) := by
  have he : Fintype.card (Fin m ↪ Fin N) ≤ N^m := by
    have ht := Fintype.card_le_of_injective
      (fun a : Fin m ↪ Fin N => (a : Fin m → Fin N))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simpa only [Fintype.card_fun,Fintype.card_fin] using ht
  simp only [Request,Fintype.card_prod,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul he he)

omit [Nonempty X] [Nonempty Y] in
theorem avg_sum {I : Type} [Fintype I] (g : X → Y → I → ℝ) :
    avg (fun x => avg (fun y => ∑ i, g x y i)) =
      ∑ i, avg (fun x => avg (fun y => g x y i)) := by
  simp only [avg,← sum_div]
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => ∑ y, g x y i)]
  exact congrArg (fun z : ℝ => z / Fintype.card Y / Fintype.card X)
    (sum_congr rfl fun _ _ => sum_comm)

theorem select_lists {I : Type} [Fintype I]
    (g : X → Y → I → ℝ) (hp : ∀ x y i, 0 ≤ g x y i)
    {t : ℝ} (hm : ∀ i, avg (fun x => avg (fun y => g x y i)) ≤ t)
    (ht : (Fintype.card I:ℝ)*t < 1) : ∃ x y, ∀ i, g x y i < 1 := by
  by_contra! hh
  have he (x : X) (y : Y) : (1:ℝ) ≤ ∑ i, g x y i := by
    obtain ⟨i,hi⟩ := hh x y
    exact hi.trans (single_le_sum (fun j _ => hp x y j) (mem_univ i))
  have hz := avg_le (fun x => avg_le (he x))
  rw [avg_sum] at hz
  simp only [avg_const] at hz
  have hl := (hz.trans (sum_le_sum (s := univ) fun i _ => hm i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  exact ht.not_ge hl

end LogRank.Grid
