module

public import LogRank.FastInvWick

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I A : Type} [Fintype I] {N n : ℕ}

def poly (U : Tape I n → ℝ) (g : I → ℂ) : ℂ := ∑ x, (U x:ℂ) * mono x g

def sqMean (N : ℕ) (F : (I → ℂ) → ℂ) :=
  ∑ x : Nodes I N, prob x * Complex.normSq (F (coord x))

def vsq (N : ℕ) [Fintype A] (F : A → (I → ℂ) → ℂ) := ∑ a, sqMean N (F a)

theorem sqMean_nn (F : (I → ℂ) → ℂ) : 0 ≤ sqMean N F :=
  sum_nonneg fun _ _ => mul_nonneg (prob_nn _) (Complex.normSq_nonneg _)

theorem mean_mul (c : ℂ) (F : (I → ℂ) → ℂ) :
    mean N (fun g => c * F g) = c * mean N F := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem mean_sum [Fintype A] (F : A → (I → ℂ) → ℂ) :
    mean N (fun g => ∑ a, F a g) = ∑ a, mean N (F a) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem poly_pair (hn : n ≤ N) (U : Tape I n → ℝ) (hu : Invariant U) :
    sqMean N (poly U) = (n.factorial:ℝ) * en U := by
  apply Complex.ofReal_injective
  have he (g : I → ℂ) :
      poly U g * conj (poly U g) =
        ∑ x, (U x:ℂ) * ∑ y, (U y:ℂ) * (mono x g * conj (mono y g)) := by
    simp only [poly,map_sum,map_mul,Complex.conj_ofReal]
    rw [sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  change (↑(∑ x : Nodes I N, prob x * Complex.normSq (poly U (coord x))) : ℂ) = _
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,← Complex.mul_conj,he]
  change mean N (fun g => ∑ x, (U x:ℂ) * ∑ y, (U y:ℂ) * (mono x g * conj (mono y g))) = _
  simp only [mean_sum,mean_mul]
  change (∑ x, (U x:ℂ) * ∑ y, (U y:ℂ) * wick N x y) = _
  simp only [wick_eval hn hu]
  rw [en_sum,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  exact sum_congr rfl fun x _ => by rw [Complex.ofReal_pow]; ring

theorem poly_perm (U : Tape I n → ℝ) (σ : Perm (Fin n)) (g : I → ℂ) :
    poly (fun y => U (y ∘ σ)) g = poly U g := by
  let e := σ.symm.arrowCongr (Equiv.refl I)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change (U (x ∘ σ):ℂ) * mono x g = (U (x ∘ σ):ℂ) * mono (x ∘ σ) g
  rw [mono_perm]

theorem poly_shuffle (U : Tape I n → ℝ) :
    poly (Match.shuffle U) = poly U := by
  funext g
  have hh : (Fintype.card (Perm (Fin n)):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [poly,Match.shuffle,Match.av,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_sum,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  change _ * ∑ σ : Perm (Fin n), poly (fun x => U (x ∘ σ)) g = _
  simp only [poly_perm,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hh]
  rfl

theorem poly_le (hn : n ≤ N) (U : Tape I n → ℝ) :
    sqMean N (poly U) ≤ (n.factorial:ℝ) * en U := by
  rw [← poly_shuffle,poly_pair hn _ (Match.shuffle_perm U)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : en (Match.shuffle U) = U ⬝ᵥ Match.shuffle U := by
    rw [en,Match.shuffle_pair,Match.shuffle_invariant _ (Match.shuffle_perm _)]
  have hh := en_nn (U-Match.shuffle U)
  rw [en_sub,← h] at hh
  linarith

theorem poly_cons (U : Tape I (n+1) → ℝ) (g : I → ℂ) :
    poly U g = ∑ i, g i * poly (fun x => U (Match.cons i x)) g := by
  simp only [poly,csum_cons,mono_cons,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.Square.Fast
