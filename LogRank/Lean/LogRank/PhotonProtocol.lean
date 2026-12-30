module

public import LogRank.PhotonRead

/-! An explicit one-way protocol with a return bit. Only the common linear readout is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {v : X → I → ℝ} {u : X → J → ℝ} {L : Y → Matrix J I ℝ}

def size (I J : Type) [Fintype I] [Fintype J] := Fintype.card J + (Fintype.card I + 1)

theorem count_read (h : Halo.Reads f v u L a) (ha : 1 ≤ a) :
    fraction a * log (Fintype.card (Set.range f)) ≤ log (size I J) := by
  obtain ⟨_,ht⟩ := all_tests _ _ _ h ha
  simpa only [size,Fintype.card_sum,Fintype.card_unit]
    using rows_bound ht (frac_pos a).le (frac_le ha)

theorem linear_protocol (h : Halo.Reads f v u L a) (ha : 1 ≤ a)
    (hn : log (size I J) ≤ fraction a * (n * log 2)) :
    detCommComplexity f ≤ n+1 := by
  obtain ⟨_,ht⟩ := all_tests _ _ _ h ha
  apply (protocol (n := n) ht (frac_pos a) (frac_le ha) ?_).cost_le
  simpa only [size,Fintype.card_sum,Fintype.card_unit] using hn

theorem easy (h : Halo.Reads f v u L a)
    (ha : 1 ≤ a) (hna : a ≤ (m:ℝ)) (hc : size I J ≤ 2^k) :
    detCommComplexity f ≤ m * k + 1 := by
  have hpos : 0 < a := zero_lt_one.trans_le ha
  have h₁ : 1 ≤ fraction a * m := by
    have hs : (1+√a)^2 ≤ 4*(m:ℝ) := by
      nlinarith [sq_nonneg (1-√a), sq_sqrt hpos.le]
    rw [fraction,div_mul_eq_mul_div]
    exact (one_le_div (by positivity)).mpr hs
  have hl := log_le_log (by unfold size; positivity : (0:ℝ) < size I J)
    (show ((size I J):ℝ) ≤ (2:ℝ)^k by exact_mod_cast hc)
  apply linear_protocol h ha
  rw [log_pow] at hl
  rw [Nat.cast_mul,mul_assoc,← mul_assoc]
  exact hl.trans (le_mul_of_one_le_left (by positivity) h₁)

end LogRank.Photon
