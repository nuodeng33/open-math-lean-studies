module

public import LogRank.SieveTail
public import LogRank.AimBase

/-! One matching test covers all admissible directions after the output maps have been chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



theorem select (hR : Frost.Scale d e t) (hr : r ≤ t^e)
    (h : Regular (charge t d a) (fun i => flat (F i)) U)
    (hc : colRank F ≤ r) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      avg U (fun i => probe Q (F i) w) ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) :
    U.card ≤ 2*(safe U F A S t d a).card := by
  by_contra hh
  let V := U.filter fun i => ¬ Escape (F i) (A i * Sᵀ) t d a
  have hV : V ⊆ U := filter_subset _ _
  have hcard : (safe U F A S t d a).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hv (i : V) : ∃ v, Covered (F i) t a v ∧
      ¬ Aim.Good (A i * Sᵀ) v ((t^d:ℕ):ℝ)⁻¹ := by
    have hx := (mem_filter.mp i.property).2
    exact not_forall.mp hx |>.imp fun _ ha => not_imp.mp ha
  choose v hvc hvg using hv
  have hw (i : V) := Aim.normalize hR.pos (hvg i) (hb i (hV i.property))
    (he i (hV i.property))
  choose w B c hw₁ hw₂ hw₃ hw₄ hw₅ using hw
  refine Lens.Left.no_tests hR hr (card_pos.mp (by omega : 0 < V.card)) hQ hm
    ((Covered.rank hvc).trans hc) (fun i => (hvc i).1) hw₁ hw₂ hw₃ hw₄ hw₅ ?_
  intro j
  have hl : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast (by omega : U.card ≤ 2 * V.card)
  refine (tail hR h hQ hV hvc (hw₁ j) (hp _ (hw₁ j))).trans ?_
  exact (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq (by ring)

end LogRank.Sieve
