module

public import Packing.Main

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter AlgebraicBoundary

namespace Scale

variable {m h t r : ℕ} {A : Finset ℕ} {ι : Type} [Fintype ι] {x : ι → ℕ}

def exponent (h : ℕ) := 12*(h:ℝ)/rate h

lemma exponent_pos (ph : 0 < h) : 0 < exponent h := by
  have p := rate_pos ph
  unfold exponent
  positivity

lemma Efficient.saving (e : Efficient m r h t) : (m:ℝ)^exponent h ≤ Scale.saving h t := by
  have hp : 0 < (rate h:ℝ) := by exact_mod_cast rate_pos e.ph
  have le : (m:ℝ) ≤ (2:ℝ)^steps h t := by exact_mod_cast e.cap
  apply (Real.rpow_le_rpow (by positivity) le (exponent_pos e.ph).le).trans_eq
  unfold exponent Scale.saving
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),Nat.cast_pow,Nat.cast_ofNat,
    ←Real.rpow_natCast]
  congr 1
  unfold steps
  push_cast
  field_simp

lemma Law.powers (h' : Law A m h t x) (e : Efficient m r h t) (le : (t:ℝ) ≤ T m) :
    (∀ a, atom x a ≤ 32*h/(m:ℝ)) ∧
    ∀ L : ℕ, (budget h:ℝ)*T m ≤ L → ∀ a : ℕ, atom (samples x L) a ≤ (m:ℝ)^(-(2+exponent h)) := by
  have pos : 0 < m := by have := e.total;omega
  refine ⟨fun a => (le_div_iff₀ (by positivity)).mpr (h'.small a),?_⟩
  intro L many a
  have count : budget h*t ≤ L := by
    have le' := (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) (budget h))).trans many
    exact_mod_cast le'
  have nn : 0 ≤ atom (samples x L) a := by
    unfold atom
    exact Finset.expect_nonneg (fun _ _ => by split <;> norm_num)
  have cap := h'.diffuse _ count a
  rw [Real.rpow_neg (by positivity),←one_div,le_div_iff₀ (by positivity),
    Real.rpow_add (by positivity),Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e.saving (by positivity)) nn).trans cap

lemma short_clock (ph : 0 < h) :
    ∀ᶠ m : ℕ in atTop, (cycles m h:ℝ) ≤ T m := by
  filter_upwards [T_atTop.eventually_ge_atTop 2] with m big
  have step : (16:ℝ) ≤ rate h := by
    exact_mod_cast (show 16 ≤ rate h by unfold rate;nlinarith)
  have bound : (cycles m h:ℝ) < T m/rate h+1 := Nat.ceil_lt_add_one
    (div_nonneg (by linarith) (by positivity))
  have less : T m / rate h ≤ T m/16 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) step
  linarith only [bound,less,big]

end Scale

end
end MultiplicationBudget.Packing
