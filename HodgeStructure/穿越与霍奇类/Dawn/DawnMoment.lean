import DawnJet
import DawnRing

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h : ℕ} [NeZero h]

def total (a : ZMod h → ℤ) := ∑ j, a j
def torque (a : ZMod h → ℤ) := ∑ j, a j * (j.val:ℤ)

theorem square_word (I : Ideal ℤ[X]) (hx : (X+1)^2 ∈ I) (n : ℕ) :
    let r := Ideal.Quotient.mk I
    r ((-X)^n) = 1 - (n:ℤ[X] ⧸ I)*r (X+1) := by
  intro r
  have hz : r (X+1) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : r (-X) = 1-r (X+1) := by rw [map_neg,map_add,map_one]; ring
    rw [pow_succ,map_mul,ih,hs,Nat.cast_succ]
    linear_combination (n:ℤ[X] ⧸ I) * hz

theorem read_moments (s : ℤ) (z : ZMod h → ℤ) :
    word z ∈ pair ((X+1)^2) (9-C s*(X+1)) ↔ twoJets s (total z) (torque z) := by
  let I := pair ((X+1)^2) (9-C s*(X+1))
  let r := Ideal.Quotient.mk I
  have hx : (X+1)^2 ∈ I := first _ _
  have he : r (word z) = r (C (total z)-C (torque z)*(X+1)) := by
    unfold word total torque
    rw [map_sum,map_sub,map_mul,map_sum,map_sum,map_sum,map_sum,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [map_mul,square_word I hx,map_mul,map_natCast,map_mul,map_natCast]
    dsimp [r]
    ring
  rw [←jet]
  exact (Ideal.Quotient.eq_zero_iff_mem (I:=I)).symm.trans
    ((congrArg (fun a => a = 0) he).to_iff.trans Ideal.Quotient.eq_zero_iff_mem)

end
end LocalArity
