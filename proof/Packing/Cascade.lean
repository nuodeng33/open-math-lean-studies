module

public import Packing.KernelMean

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {N H u : ℕ} [NeZero N] {ι κ : Type} [Fintype ι] [Fintype κ]
  {x : ℕ → ι → ℕ} {y : κ → ℕ} {M : ℕ → ℕ}

structure Separate (H u : ℕ) (M : ℕ → ℕ) (x : ℕ → ι → ℕ) : Prop where
  low : ∀ j < u, ∀ i, 2*H*M j < x j i
  high : ∀ j < u, ∀ i, x j i ≤ M (j+1)
  double : ∀ j < u, 2*M j ≤ M (j+1)

omit [Fintype ι] in
lemma Separate.first (h : Separate H (u+1) M x) : Separate H u M x :=
  ⟨fun _ hj => h.low _ (Nat.lt_succ_of_lt hj),fun _ hj => h.high _ (Nat.lt_succ_of_lt hj),
    fun _ hj => h.double _ (Nat.lt_succ_of_lt hj)⟩

def density (H u : ℕ) (y : κ → ℕ) (x : ℕ → ι → ℕ) (t : ZMod N) :=
  ‖transform N y t‖^2 * ∏ j ∈ Finset.range u, kernel H (x j) t

lemma density_next (H u : ℕ) (y : κ → ℕ) (x : ℕ → ι → ℕ) (t : ZMod N) :
    density H (u+1) y x t = density H u y x t * kernel H (x u) t := by
  rw [density,Finset.prod_range_succ,←mul_assoc,density]

variable [NeZero H] [Nonempty ι] [Nonempty κ]

theorem cascade (h : Separate H u M x) (small : ∀ i, y i ≤ M 0)
    (inj : Function.Injective y) (room : 2*H*M u < N) :
    embedSignal (N := N) (density H u y x) ∈ spectrum N (2*H*M u) ∧
    (𝔼 t : ZMod N, density H u y x t) =
      (1/(Fintype.card κ:ℝ))*(2/(H:ℝ))^u := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne H)
  induction u with
  | zero =>
    have le : M 0 ≤ 2*H*M 0 := Nat.le_mul_of_pos_left _ (by positivity)
    have init : (density H 0 y x : ZMod N → ℝ) = fun t => ‖transform N y t‖^2 := by
      funext t
      simp [density]
    rw [init,pow_zero,mul_one]
    exact ⟨spectrum_mono le (square_spectrum N small),
      average_transform N inj (fun i => ((small i).trans le).trans_lt room)⟩
  | succ u ih =>
    have inc : 2*H*M u+M (u+1)*H ≤ 2*H*M (u+1) := by
      linarith only [Nat.mul_le_mul_left H (h.double _ (Nat.lt_succ_self u))]
    obtain ⟨spec,mean⟩ := ih h.first (by omega)
    have fits (i : ι) : 2*H*M u+x u i*H < N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right H (h.high u (Nat.lt_succ_self _) i)) _).trans_lt
        (inc.trans_lt room)
    constructor
    · apply spectrum_mono inc
      have eq : embedSignal (N := N) (density H (u+1) y x) =
          embedSignal (density H u y x) * embedSignal (kernel H (x u)) := by
        funext t
        rw [embedSignal,density_next,Pi.mul_apply,Complex.ofReal_mul]
        rfl
      rw [eq]
      exact spectrum_product spec (kernel_spectrum N H (h.high _ (Nat.lt_succ_self _)))
    simp only [density_next,kernel_mean spec (h.low _ (Nat.lt_succ_self _)) fits,mean]
    rw [pow_succ,mul_assoc]

end
end MultiplicationBudget.Packing
