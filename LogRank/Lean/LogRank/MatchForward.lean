module

public import LogRank.MatchDetector

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L J : Type} {g : ℕ}

theorem mass_product {α : Type} [Fintype α] (f : Fin g → α → ℝ) :
    mass (fun u : Fin g → α => ∏ i, f i (u i)) = ∏ i, mass (f i) := by
  simp only [mass, dotProduct, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => f i a * f i a)).symm

theorem mass_slices {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] (I : Finset α) (f : α → β → ℝ) :
    mass (fun z : α × β => if z.1 ∈ I then f z.1 z.2 else 0) =
      ∑ i ∈ I, mass (f i) := by
  rw [mass, dotProduct, Fintype.sum_prod_type]
  trans ∑ i, if i ∈ I then mass (f i) else 0
  · refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I <;> simp [hi, mass, dotProduct]
  rw [sum_ite_mem, univ_inter]

theorem sum_tests_le {T : ℝ} (hT : 0 ≤ T)
    (I : Finset (Fin g)) (p : ℕ) (f : Finset (Fin g) → ℝ)
    (hf : ∀ S ∈ tests I p, f S ≤ T) :
    (∑ S ∈ tests I p, f S) ≤ (2:ℝ)^I.card * T := by
  have h : (tests I p).card ≤ 2^I.card := (card_filter_le _ _).trans_eq (card_powerset I)
  refine (sum_le_card_nsmul _ _ T hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT

variable [Fintype H] [Fintype L] [Fintype J]
  {v : H → ℝ} {w : L → ℝ} {Q : Matrix J (H × L) ℝ}

theorem mass_reply (Q : Matrix J (H × L) ℝ)
    (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (S : Finset (Fin g)) :
    mass (reply Q v w S) = mass (Q *ᵥ pair v w) ^ S.card := by
  let f (i : Fin g) (a : Letter H L J) :=
    if i ∈ S then Sum.elim (Q *ᵥ pair v w) (fun _ => 0) a
      else Sum.elim (fun _ => 0) (pair v w) a
  have hi (i : Fin g) : mass (f i) = if i ∈ S then mass (Q *ᵥ pair v w) else 1 := by
    rw [mass, dotProduct, Fintype.sum_sum_type]
    by_cases hi : i ∈ S
    · simp [f, hi, mass, dotProduct]
    have hp := mass_pair v w
    rw [hv, hw, one_mul] at hp
    simpa [f, hi, mass, dotProduct] using hp
  change mass (fun u : Fin g → Letter H L J => ∏ i, f i (u i)) = _
  rw [mass_product f]
  simp_rw [hi]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem detector_pure_le (hQ : Contract Q) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (I : Finset (Fin g)) (p : ℕ) :
    mass (detector Q I p *ᵥ pure v w g) ≤ 2^I.card * mass (Q *ᵥ pair v w) ^ p := by
  have hd : detector Q I p *ᵥ pure v w g =
      fun a => if a.1 ∈ tests I p then reply Q v w a.1 a.2 else 0 := by
    funext ⟨S,u⟩
    exact detector_read Q v w I p S u
  have h1 : mass (Q *ᵥ pair v w) ≤ 1 :=
    (hQ _).trans_eq ((mass_pair v w).trans (by rw [hv, hw, one_mul]))
  rw [hd, mass_slices]
  refine sum_tests_le (pow_nonneg (mass_nonneg _) p) I p _ fun S hs => ?_
  rw [mass_reply Q hv hw]
  exact pow_le_pow_of_le_one (mass_nonneg _) h1 (tests_mem.mp hs).2

end LogRank.Match
