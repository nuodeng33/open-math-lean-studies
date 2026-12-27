module

public import LogRank.GridRequests

/-! Sampling a square table whose real rank does not increase and
which has no constant square of either color of the specified size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

theorem union_price (hn : 0 < n) (hm : 2 ≤ m) :
    (Fintype.card (Request m (2^n)):ℝ)*((scale n)⁻¹ ^ m + (scale n)⁻¹ ^ m) < 1 := by
  let N := (2:ℝ)^n
  have hp : 0 < N := by unfold N; positivity
  have hx : (Fintype.card (Request m (2^n)):ℝ) ≤ 2*(N^m*N^m) := by
    unfold N
    exact_mod_cast requests m (2^n)
  have hs : scale n = N^4 := by unfold N scale; rw [Nat.mul_comm 4,pow_mul]
  rw [hs]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by positivity))
  have hh : 2 < N^m := by
    unfold N
    rw [← pow_mul]
    simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (show 1 < n*m from lt_of_lt_of_le (by decide : 1 < 1*2) (Nat.mul_le_mul hn hm))
  rw [inv_pow,← pow_mul N 4 m,Nat.mul_comm 4 m,pow_mul N m 4]
  have ht : 0 < N^m := pow_pos hp _
  generalize N^m = v at *
  field_simp
  nlinarith

theorem sample (h : ∀ b, DenseErrors f b D n) (hd : 0 < D) (hn : 0 < n) :
    ∃ (l : Fin (2^n) → X) (r : Fin (2^n) → Y),
      ¬ HasSquare (fun i j => f (l i) (r j)) (side D n) := by
  let m := side D n
  let N := 2^n
  have hm : 2 ≤ m := by
    unfold m side
    exact (by decide : 2 ≤ 16*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hn)
  let g (l : Fin N → X) (r : Fin N → Y) (i : Request m N) :=
    allColor f i.1 (l ∘ i.2.1) (r ∘ i.2.2)
  have hp l r i : 0 ≤ g l r i := by unfold g allColor; split <;> norm_num
  obtain ⟨l,r,he⟩ := select_lists g hp (fun i =>
    (expected f i.1 i.2.1 i.2.2).trans_le ((h i.1).bound hn hd m)) (union_price hn hm)
  refine ⟨l,r,?_⟩
  rintro ⟨b,a,c,hc⟩
  have hh := he (b,a,c)
  have ht : g l r (b,a,c) = 1 := ite_eq_left hc
  exact hh.ne ht

end LogRank.Grid
