module

public import RA18.ComplementBalance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform real inverse-norm statement at the first two ranks
and coranks. The budget is the original row count. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

theorem selects_complement (hm : Weighted s) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i ≤ 1) (hu : ∀ i, w i < 1)
    (hc : r+s=Fintype.card ι) : Selects A w := by
  classical
  obtain ⟨B,hB,hh⟩ := paired_exists ha hw hu hc
  obtain ⟨J,hJ,h⟩ := hm B w hB hw ht
  have hi : (Jᶜ : Finset ι).card = r := by rw [card_compl,hJ]; omega
  exact ⟨Jᶜ,hi,hh.win hB hw hu (by rwa [compl_compl]) (by rwa [compl_compl])⟩

theorem uniform_claim (hr : 1 ≤ r) (hn : r < n)
    (hm : Weighted r ∨ Weighted (n-r)) : Claim n r := by
  intro U hU
  have ha : Function.Injective U.mulVec := by
    intro x y he
    simpa only [mulVec_mulVec,hU,one_mulVec] using congrArg Uᵀ.mulVec he
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let w := fun _ : Fin n => (n:ℝ)⁻¹
  have hw : ∀ i, 0 < w i := fun _ => inv_pos.mpr hp
  have ht : (∑ i, w i) ≤ 1 := by simp [w,hp.ne']
  have hu : ∀ i, w i < 1 := fun _ =>
    (inv_lt_one₀ hp).mpr (by exact_mod_cast (show 1 < n by omega))
  have hs : Selects U w := by
    rcases hm with h|h
    · exact h _ _ ha hw ht
    exact selects_complement h ha hw ht hu (by rw [Fintype.card_fin];omega)
  obtain ⟨I,hI,hg⟩ := hs
  refine ⟨⟨I,hI⟩,(valid_iff _ _).mpr (fun x => ?_)⟩
  have hz := hg x
  unfold w at hz
  rw [← mul_sum,show (∑ i, ((U *ᵥ x) i)^2) = sq x from isometry_sq hU x,
    inv_mul_le_iff₀ hp] at hz
  exact hz

theorem rank_or_corank_two (hr : 1 ≤ r) (hn : r < n) (h : min r (n-r) ≤ 2) :
    Claim n r := by
  apply uniform_claim hr hn
  rcases min_le_iff.mp h with hh | hh
  · exact Or.inl (below_three _ hr (by omega))
  exact Or.inr (below_three _ (by omega) (by omega))

/-- A single weighted six-label theorem would settle all real rank
three and corank three instances, regardless of the row count. -/
theorem rank_or_corank_three (hr : 1 ≤ r) (hn : r < n) (h : min r (n-r) ≤ 3)
    (h₆ : ∀ (A : Frame 6 3) (w : Fin 6 → ℝ),
      Function.Injective A.mulVec → LinearIndependent ℝ (moment A) →
      (∀ i, 0 < w i) → ∑ i, w i < 1 → ¬ Obstructed A w) : Claim n r := by
  rcases h.eq_or_lt with h|h
  · have he : Weighted 3 := triple_reduction.mpr h₆
    apply uniform_claim hr hn
    rcases le_total r (n-r) with h' | h'
    · rw [min_eq_left h'] at h
      exact Or.inl (by rwa [h])
    rw [min_eq_right h'] at h
    exact Or.inr (by rwa [h])
  exact rank_or_corank_two hr hn (by omega)

end RA18.Weight
