module

public import LogRank.SpectrumUniform

/-! Translate the mean-square constraint to an exact count of adversarial bit changes. No rank hypothesis on the edited table is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem difference (f g : X → Y → Bool) :
    mass (Paths.signed f - Paths.signed g) = 4*changes f g := by
  rw [mass_sum,changes,card_filter,Nat.cast_sum,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Paths.signed,Matrix.sub_apply,Matrix.of_apply]
  cases hf : f i j <;> cases hg : g i j <;> norm_num

theorem edit_mass {a : ℝ} (he : (↑(s+1:ℕ):ℝ)*changes f g ≤ a^2*(Fintype.card X*Fintype.card Y)) :
    √(mass (Paths.signed f - Paths.signed g)) ≤ areaRoot X Y*(2*|a|/√(s+1:ℕ)) := by
  rw [difference]
  apply le_of_sq_le_sq _ (by unfold areaRoot;positivity)
  rw [sq_sqrt (by positivity),mul_pow,areaRoot,sq_sqrt (by positivity),div_pow,mul_pow,sq_abs,
    sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  push_cast at he ⊢
  linarith only [he]

theorem Barrier.changed (h : Barrier f s c) (h₀ : 1 ≤ 2*L)
    (hc : ⌊Volume.charge s L⌋₊+2 ≤ c) {a : ℝ}
    (he : (↑(s+1:ℕ):ℝ)*changes f g ≤ a^2*(Fintype.card X*Fintype.card Y))
    (hb : 0 ≤ B') (hl : 8*B'*height (s+1)+2*|a| ≤ L) :
    Plenty (Paths.signed g) (s+1) (B'/2) := by
  have hs : √(s+1:ℕ) ≠ 0 := by positivity
  apply ((h L h₀ hc).2 (Paths.signed g) _ B' (edit_mass he) hb
    (by rwa [mul_div_cancel₀ _ hs])).2.2
  intro i j
  cases hxy : g i j <;> simp [Paths.signed,hxy]

end LogRank.Spectrum
