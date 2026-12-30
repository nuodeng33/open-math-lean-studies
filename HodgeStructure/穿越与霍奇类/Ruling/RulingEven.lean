import RulingCount

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem scale_output (C : ℤ) (w : Wds I c) :
    alternate (fun u => C * traceTable I c u) w =
      delta (origin I c) w * (C * ∑ y, delta (origin I c) y * traceTable I c y) := by
  rw [extract (origin I c)]
  apply congrArg (delta (origin I c) w * ·)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem orientation (C : ℤ) (hc : 0 < C) :
    ∃ m : ℤ, 0 < m ∧ ∀ w : Wds I c, alternate (fun u => C * traceTable I c u) w =
      delta (origin I c) w * m :=
  ⟨_,mul_pos hc (peak c),scale_output c C⟩

omit [DecidableEq G] in
theorem size (I : Type*) [Fintype I] (c : DoubleCover G) :
    Fintype.card (Positions I c) = Fintype.card I * Fintype.card G := by
  rw [Fintype.card_congr (origin I c),Fintype.card_prod]

theorem half_cyclic (n : ℕ) [NeZero (2*n)] :
    Fintype.card (EvenSide (cyclic n)) = n := by
  have h := card_half (cyclic n)
  rw [ZMod.card] at h
  omega

theorem even (s n : ℕ) [NeZero (2*n)] (C : ℤ) (hc : 0 < C) :
    let p := cyclic n
    Fintype.card (Positions (Fin s) p) = s * (2*n) ∧
    traceTable (Fin s) p (marker (Fin s) p) =
      (Nat.factorial n : ℤ)^s * 2 ^ (s*n) ∧
    ∃ m : ℤ, 0 < m ∧ ∀ w : Wds (Fin s) p,
      alternate (fun u => C * traceTable (Fin s) p u) w =
        delta (origin (Fin s) p) w * m := by
  refine ⟨?_,?_,orientation (cyclic n) C hc⟩
  · rw [size,Fintype.card_fin,ZMod.card]
  · rw [count,half_cyclic,Fintype.card_fin]

set_option maxRecDepth 2048 in
theorem thirty :
    let p := cyclic 3
    Fintype.card (Positions (Fin 5) p) = 30 ∧
    traceTable (Fin 5) p (marker (Fin 5) p) = 254803968 ∧
    ∃ m : ℤ, 0 < m ∧ ∀ w : Wds (Fin 5) p,
      alternate (traceTable (Fin 5) p) w = delta (origin (Fin 5) p) w * m := by
  have h := even 5 3 1 zero_lt_one
  refine ⟨h.1, h.2.1.trans ?_, ?_⟩
  · decide
  · simpa only [one_mul] using h.2.2

set_option maxRecDepth 2048 in
theorem twenty_four :
    let p := cyclic 2
    Fintype.card (Positions (Fin 6) p) = 24 ∧
    traceTable (Fin 6) p (marker (Fin 6) p) = 262144 ∧
    ∃ m : ℤ, 0 < m ∧ ∀ w : Wds (Fin 6) p,
      alternate (fun u => 2^24 * traceTable (Fin 6) p u) w =
        delta (origin (Fin 6) p) w * m := by
  have h := even 6 2 (2^24) (by positivity)
  exact ⟨h.1,h.2.1.trans (by decide),h.2.2⟩

end
end RulingTrace
