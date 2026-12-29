module

public import LogRank.StatePickTerminal

/-! Budget the number of retained labels separately from the rank of the terminal dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

theorem cost_le (hb : 32 ≤ b) :
    128*(1+(b^1029+2))*2*(320*b^1177+1) ≤ b^2210 := by
  have h := high hb 1029 (by decide)
  have h' := high hb 1177 (by decide)
  calc
    _ ≤ 128*(2*b^1029)*2*(321*b^1177) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
    _ = 164352*b^2206 := by ring
    _ ≤ b^4*b^2206 := Nat.mul_le_mul_right _ ((by decide : 164352 ≤ 32^4).trans
      (Nat.pow_le_pow_left hb 4))
    _ = _ := (pow_add b 4 2206).symm

variable [Nonempty Y] {w : X → Z → ℝ} {P : X → Finset Y}

theorem ready (hb : 32 ≤ b) (hf : k ≤ b) (hc : C ≤ b)
    (hj : j ≤ b) (ht : Counts b j (fun _ => univ) P)
    (hh : Fitted f w P b 10 k C) (ha : a ≤ 2^(b^3)) :
    Ready f (8*b^2210) (2*a) := by
  obtain ⟨z,hz,hr,hp⟩ := terminal hb hf hc hh
  have hl : b^2210 ≤ 8*b^2210 := by omega
  refine ⟨X,_,z,P,univ,0,b^1029,b^1029+2,2,320*b^1177,by simp,
    fun x _ => every_row (by omega) hj ht x,hz,?_,by decide,le_rfl,?_,
    (mono_exp hb (by decide)).trans hl,by rw [zero_add];exact (cost_le hb).trans hl,?_⟩
  · have he := (view z univ).lower (avg_bounded hz _) ((avg_rank z _).trans hr)
    linarith only [he]
  · exact (Nat.mul_le_mul_left _ ha).trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by have := mono_exp hb (by decide : 3 ≤ 1029);omega))
  simpa only [Nat.cast_ofNat] using hp

end LogRank.StatePick
