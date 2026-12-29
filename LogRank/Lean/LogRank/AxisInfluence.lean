module

public import LogRank.AxisCross

/-! A bounded additive residual can move by the rounding threshold on only quadratically many axes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


def significant (x₀ : X) (a : ℕ) (F : (Fin q → X) → ℝ) :=
  univ.filter fun i => ∃ x,
    linearRadius (target a) ≤ |F (line x₀ i x) - F (fun _ => x₀)|

theorem rise {F : (Fin q → X) → ℝ} {i : Fin q} {x₀ : X}
    (h : ∀ x p, F (Function.update p i x) - F (Function.update p i x₀) =
      F (line x₀ i x) - F (fun _ => x₀)) (hi : i ∈ significant x₀ a F) :
    Rise (fun p => F p / linearRadius (target a)) i := by
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  have hp := linearRadius_pos (target a)
  rcases le_abs.mp hx with hv|hv
  · refine ⟨x₀,x,fun p => ?_⟩
    rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ hp]
    linarith only [h x p,hv]
  · refine ⟨x,x₀,fun p => ?_⟩
    rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ hp]
    linarith only [h x p,hv]

theorem few {F : (Fin q → X) → ℝ} (x₀ : X) (a : ℕ)
    (hb : ∀ p, |F p| ≤ (a:ℝ)+1)
    (h : ∀ i x p, F (Function.update p i x) - F (Function.update p i x₀) =
      F (line x₀ i x) - F (fun _ => x₀)) :
    (significant x₀ a F).card ≤ fan a := by
  let V := significant x₀ a F
  let G := fun p => F p / linearRadius (target a)
  have hh : ∀ i ∈ V, Rise G i := fun i hi => rise (h i) hi
  unfold Rise at hh
  let : Nonempty X := ⟨x₀⟩
  choose! lo hi hu using hh
  have ht := climb G lo hi V hu
  have hd : (V.card:ℝ) * linearRadius (target a) ≤ (a:ℝ)+1+(a+1) := by
    apply le_trans _ (sub_le_iff_le_add.mpr (show F (path lo hi V) ≤ (a:ℝ)+1+(a+1)+F lo by
      linarith only [(abs_le.mp (hb lo)).1,(abs_le.mp (hb (path lo hi V))).2]))
    rw [← le_div_iff₀ (linearRadius_pos _),sub_div]
    exact le_sub_iff_add_le'.mpr ht
  unfold linearRadius at hd
  rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)] at hd
  have he : (V.card:ℝ) ≤ fan a := by
    unfold fan
    push_cast
    exact hd.trans_eq (by ring)
  exact_mod_cast he

end LogRank.Axis
