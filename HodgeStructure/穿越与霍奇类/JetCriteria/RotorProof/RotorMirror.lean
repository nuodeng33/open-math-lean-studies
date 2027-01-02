import RotorSwap

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]

namespace Block
variable (b : Block I D R)

theorem paired (l : List I) (h : l.Nodup) (m : ℕ) (hm : l.length = 2 * m) :
    (b.code l)ᴴ = ((-1:R)^m) • b.code l := by
  induction m generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by simpa using hm)
    simp [e, code]
  | succ m ih =>
    obtain ⟨i, j, l, rfl⟩ : ∃ i j l', l = i :: j :: l' := by
      match l with
      | [] => simp at hm
      | [_] => simp only [List.length_cons, List.length_nil] at hm; omega
      | i :: j :: l => exact ⟨_, _, _, rfl⟩
    have f : b.code (i :: j :: l) = b.c i * (b.c j * b.code l) := rfl
    rw [List.nodup_cons] at h
    obtain ⟨k, u⟩ := List.nodup_cons.mp h.2
    have m' : l.length = 2 * m := by simp only [List.length_cons] at hm; omega
    have g : (j :: l).length = 2 * m + 1 := by rw [List.length_cons, m']
    have j' := b.swap j l u
    have i' := b.swap i (j :: l) h.2
    rw [ite_eq_right k, one_mul, m', (even_two_mul m).neg_one_pow, one_smul] at j'
    rw [ite_eq_right h.1, one_mul, g, pow_succ, (even_two_mul m).neg_one_pow, one_mul,
      neg_one_smul] at i'
    change b.c i * (b.c j * b.code l) = - (b.c j * b.code l * b.c i) at i'
    rw [f, conjTranspose_mul, conjTranspose_mul, b.skew, b.skew, ih l u m', Matrix.mul_neg,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.smul_mul, Matrix.smul_mul,
      ← j', ← neg_eq_iff_eq_neg.mpr i', pow_succ, mul_neg_one, neg_smul, smul_neg]

theorem adjoint (s : Finset I) (m : ℕ) (h : s.card = 2 * m) :
    (b.word s)ᴴ = ((-1:R)^m) • b.word s := by
  exact b.paired _ (s.sort_nodup _) m (by rw [Finset.length_sort, h])

end Block
end Rotor