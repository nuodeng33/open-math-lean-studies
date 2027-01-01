import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Lemmas

namespace FermatTate
noncomputable section

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem Sign.mul {x y : ℤ} (h : Sign x) (g : Sign y) : Sign (x * y) := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> norm_num [Sign]

theorem Sign.sq {x : ℤ} (h : Sign x) : x*x = 1 := by
  rcases h with rfl | rfl <;> norm_num

theorem Sign.cancel {x y z : ℤ} (h : Sign x) (e : z = y*x) : y = z*x := by
  rw [e,mul_assoc,h.sq,mul_one]

theorem row_seven {a b c d e f : ℤ} (ha : Sign a) (hb : Sign b)
    (hc : Sign c) (hd : Sign d) (he : Sign e) (hf : Sign f)
    (h : 7 ∣ a+b+2*(c+d)+3*(e+f)) :
    (a = b ∧ c = d ∧ e = f) ∨ (a = -b ∧ c = -d ∧ e = -f) := by
  unfold Sign at *
  omega

theorem row_five {a b c x y : ℤ} (ha : Sign a) (hb : Sign b) (hc : Sign c)
    (hx : Sign x) (hy : Sign y) : ¬ 5 ∣ (x + 2*y)*(a+b+c) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    unfold Sign at * <;> omega


abbrev Box := Fin 3 × Fin 2

theorem same_flip {a b c δ : ℤ} (h : Sign c)
    (e : c*b = δ*(c*a)) : b = δ*a := by
  rcases h with rfl | rfl <;> simpa using e

theorem sign_grid (s : Box → ℤ) (A : Fin 3 → ℤ) (B : Fin 2 → ℤ)
    (hs : ∀ i, Sign (s i)) (ha : ∀ i, Sign (A i)) (hb : ∀ j, Sign (B j))
    (h7 : 7 ∣ ∑ ij : Box, (ij.1.val+1 : ℤ) * (A ij.1 * s ij))
    (h5 : 5 ∣ ∑ ij : Box, (ij.2.val+1 : ℤ) * (B ij.2 * s ij)) :
    False := by
  rw [Fintype.sum_prod_type] at h7 h5
  simp [Fin.sum_univ_succ] at h7 h5
  have E : 7 ∣ A 0*s (0,0)+A 0*s (0,1)+
      2*(A 1*s (1,0)+A 1*s (1,1))+3*(A 2*s (2,0)+A 2*s (2,1)) := by
    convert h7 using 1
    ring
  obtain ⟨δ,hδ,h0,h1,h2⟩ : ∃ δ : ℤ, Sign δ ∧ s (0,1) = δ*s (0,0) ∧
      s (1,1) = δ*s (1,0) ∧ s (2,1) = δ*s (2,0) := by
    rcases row_seven ((ha _).mul (hs _)) ((ha _).mul (hs _))
        ((ha _).mul (hs _)) ((ha _).mul (hs _))
        ((ha _).mul (hs _)) ((ha _).mul (hs _)) E with ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact ⟨1, Or.inl rfl, same_flip (ha 0) (by rw [one_mul,x]),
        same_flip (ha 1) (by rw [one_mul,y]), same_flip (ha 2) (by rw [one_mul,z])⟩
    · exact ⟨-1, Or.inr rfl, same_flip (ha 0) (by rw [neg_one_mul,x,neg_neg]),
        same_flip (ha 1) (by rw [neg_one_mul,y,neg_neg]),
        same_flip (ha 2) (by rw [neg_one_mul,z,neg_neg])⟩
  rw [h0,h1,h2] at h5
  apply row_five (hs (0,0)) (hs (1,0)) (hs (2,0)) (hb 0) ((hb 1).mul hδ)
  convert h5 using 1
  ring

end
end FermatTate
