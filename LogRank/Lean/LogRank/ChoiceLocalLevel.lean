module

public import LogRank.ChoiceLocalCap

/-! For each rank cap and tree height the logarithmic rank correction survives global perturbation and arbitrary local reselection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

open JointAddress (Resists)

theorem level (hr : 1024*2^h ≤ Nat.log 2 r) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 16*height (commMatrix f).rank ∧
      4*3^h ≤ detCommComplexity f ∧
      detCommComplexity f ≤ 6*height r+200*3^h ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k : ℕ, 2^(408*2^h+121)*k^4 ≤ demand r → ∀ b ≤ 4*3^h,
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  let d := Nat.log 2 r - 408*2^h
  have hd : d+408*2^h = Nat.log 2 r := by unfold d; omega
  obtain ⟨hd₀,hh,hr'⟩ := fit hd hr
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := select_width hd₀
  obtain ⟨X,Y,_,_,_,_,f,hf,h₅,h₆,h₇⟩ := tree hn h₁ h
  have ht := height_mono hf
  rw [binary] at ht
  have hp : 1 ≤ letters n/2^12 := by
    rw [Nat.le_div_iff_mul_le (by positivity),one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ 4*n)
  rw [hd] at h₅
  have hv : d+1 ≤ height r := by unfold height; omega
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,
    h₅.trans (Nat.pow_log_le_self _ hr'),by omega,
    JointAddress.depth (h₇ 1 hp),by omega,SlotMix.every (computes_min f),?_⟩
  intro k hk b hb
  have hw := (h₇ k (threshold hn hd hr h₂ hk)).mono hb
  exact ⟨hw,hw.no_patch⟩

end LogRank.ChoiceLocal
