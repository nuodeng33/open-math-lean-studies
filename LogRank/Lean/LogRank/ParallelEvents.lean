module

public import LogRank.GraphScale

/-! The probability of a constant principal square on a prescribed
list of positions. Its color can depend on the coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

open Signal

abbrev Lists (X Y : Type) (N : ℕ) := (Fin N → X) × (Fin N → Y)

def hit (f : X → Y → Bool) (a : Fin m ↪ Fin N) (z : Lists X Y N) : ℝ :=
  ∑ b : Bool, allColor f b (z.1 ∘ a) (z.2 ∘ a)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem hit_nn (f : X → Y → Bool) (a : Fin m ↪ Fin N) (z : Lists X Y N) :
    0 ≤ hit f a z :=
  sum_nonneg fun _ _ => by unfold allColor; split <;> norm_num

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem hit_one {z : Lists X Y N} {a : Fin m ↪ Fin N}
    (h : ∀ i j, f (z.1 (a i)) (z.2 (a j)) = b) : 1 ≤ hit f a z := by
  have he : allColor f b (z.1 ∘ a) (z.2 ∘ a) = 1 := ite_eq_left h
  unfold hit
  exact he.symm.le.trans (single_le_sum
    (f := fun c => allColor f c (z.1 ∘ a) (z.2 ∘ a))
    (fun _ _ => by unfold allColor; split <;> norm_num) (mem_univ b))

theorem DenseErrors.hit_bound (h : ∀ b, DenseErrors f b D n) (hn : 0 < n) (hd : 0 < D)
    (a : Fin (side D n) ↪ Fin N) :
    avg (hit f a) ≤ 4*((scale n)⁻¹ ^ side D n) := by
  rw [avg_prod]
  unfold hit
  rw [avg_sum]
  apply (sum_le_sum (s := univ) fun b _ => (expected f b a a).trans_le
    ((h b).bound hn hd _)).trans
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

omit [Nonempty X] in
theorem avg_power (g : X → ℝ) (t : ℕ) :
    avg (fun z : Fin t → X => ∏ i, g (z i)) = (avg g)^t := by
  rw [avg,avg,div_pow,Fintype.sum_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem DenseErrors.parallel (h : ∀ b, DenseErrors f b D n) (hn : 0 < n) (hd : 0 < D)
    (a : Fin (side D n) ↪ Fin N) (t : ℕ) :
    avg (fun z : Fin t → Lists X Y N => ∏ i, hit f a (z i)) ≤
      (4*((scale n)⁻¹ ^ side D n))^t := by
  rw [avg_power (hit f a)]
  have hz : 0 ≤ avg (hit f a) :=
    div_nonneg (sum_nonneg fun i _ => hit_nn _ _ _) (by positivity)
  exact pow_le_pow_left₀ hz (DenseErrors.hit_bound h hn hd a) t

end LogRank.Grid
