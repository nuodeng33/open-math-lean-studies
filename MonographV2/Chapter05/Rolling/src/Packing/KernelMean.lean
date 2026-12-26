module

public import Packing.Kernel

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators

variable {N H u v : ℕ} [NeZero N] {ι : Type} [Fintype ι]
  {x : ι → ℕ} {f : ZMod N → ℝ}

def embedSignal (f : ZMod N → ℝ) : Signal N := fun t => (f t : ℂ)

lemma kernel_lift (N H : ℕ) [NeZero N] (x : ι → ℕ) :
    embedSignal (kernel H x) = (fun _ : ZMod N => 1/(H:ℂ)) +
      blend (fun i => square N (multiples H (x i))) := by
  funext t
  rw [embedSignal,kernel,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,avg_real]
  rfl

lemma kernel_spectrum (N H : ℕ) [NeZero N] (small : ∀ i, x i ≤ v) :
    embedSignal (kernel H x) ∈ spectrum N (v*H) := by
  rw [kernel_lift]
  refine Submodule.add_mem _ (spectrum_const _ N (v*H)) (spectrum_blend fun i =>
    square_spectrum N (fun j => ?_))
  exact Nat.mul_le_mul (small i) j.isLt.le

lemma multiples_gap {a : ℕ} (large : u < a) (i j : Fin H) (ne : i ≠ j) :
    u+multiples H a i < multiples H a j ∨ u+multiples H a j < multiples H a i := by
  have inc (k l : Fin H) (lt : k < l) : u+multiples H a k < multiples H a l := by
    have le := Nat.mul_le_mul_left a (show k.val+1 ≤ l.val from lt)
    rw [Nat.mul_succ] at le
    unfold multiples
    omega
  exact (lt_or_gt_of_ne ne).imp (inc i j) (inc j i)

variable [Nonempty ι] [NeZero H]

theorem kernel_mean (hf : embedSignal f ∈ spectrum N u) (large : ∀ i, u < x i)
    (room : ∀ i, u+x i*H < N) :
    (𝔼 t, f t * kernel H x t) = (𝔼 t, f t) * (2/(H:ℝ)) := by
  have eq (i : ι) : (𝔼 t, embedSignal f t * square N (multiples H (x i)) t) =
      (𝔼 t, embedSignal f t)/(H:ℂ) := by
    apply (square_mean hf (multiples_gap (large i)) (fun k => ?_)).trans
    · rw [Fintype.card_fin]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ k.isLt.le) _).trans_lt (room i)
  apply Complex.ofReal_injective
  rw [avg_real,Complex.ofReal_mul,avg_real,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  simp only [Complex.ofReal_mul]
  change (𝔼 t, embedSignal f t * embedSignal (kernel H x) t) = (𝔼 t, embedSignal f t) * (2/(H:ℂ))
  rw [kernel_lift]
  simp only [Pi.add_apply,mul_add,Finset.expect_add_distrib,←Finset.expect_mul,average_blend,eq,
    Fintype.expect_const]
  ring

end
end MultiplicationBudget.Packing
