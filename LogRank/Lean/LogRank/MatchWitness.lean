module

public import LogRank.MatchForward

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L J : Type} {g : ℕ}

def idle (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ) (I : Finset (Fin g)) (i : Fin g) :
    H × L → ℝ :=
  if i ∈ I then fun z => -E z.1 z.2 else pair v w

def source (c : J → ℝ) (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I S : Finset (Fin g)) (i : Fin g) : Letter H L J → ℝ :=
  if i ∈ S then Sum.elim c (fun _ => 0) else Sum.elim (fun _ => 0) (idle v w E I i)

def liftWord (c : J → ℝ) (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I S : Finset (Fin g)) (u : Fin g → Letter H L J) : ℝ :=
  ∏ i, source c v w E I S i (u i)

def witness (c : J → ℝ) (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (I : Finset (Fin g)) (p : ℕ) : Output H L J g → ℝ :=
  fun z => if z.1 ∈ tests I p then liftWord c v w E I z.1 z.2 else 0

variable [Fintype H] [Fintype L] [Fintype J] {v : H → ℝ} {w : L → ℝ}
  {E : Matrix H L ℝ} {c : J → ℝ} {T : ℝ} {I S : Finset (Fin g)}

omit [Fintype J] in
theorem mass_idle (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (E : Matrix H L ℝ)
    (I : Finset (Fin g)) (i : Fin g) :
    mass (idle v w E I i) = if i ∈ I then mMass E else 1 := by
  unfold idle
  split
  · simp [mass, dotProduct, Fintype.sum_prod_type, mMass]
  rw [mass_pair, hv, hw, one_mul]

theorem mass_source (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (c : J → ℝ) (E : Matrix H L ℝ) (I S : Finset (Fin g)) (i : Fin g) :
    mass (source c v w E I S i) =
      if i ∈ S then mass c else if i ∈ I then mMass E else 1 := by
  rw [mass, dotProduct, Fintype.sum_sum_type]
  by_cases hi : i ∈ S
  · simp [source, hi, mass, dotProduct]
  simpa [source, hi, mass, dotProduct] using mass_idle hv hw E I i

theorem mass_liftWord_le (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hc : c ⬝ᵥ c ≤ T) (he : mMass E ≤ T) (hs : S ⊆ I) :
    mass (liftWord c v w E I S) ≤ T ^ I.card := by
  unfold liftWord
  rw [mass_product]
  calc
    _ ≤ ∏ i, if i ∈ I then T else 1 := by
      refine prod_le_prod₀ (fun i _ => mass_nonneg _) fun i _ => ?_
      rw [mass_source hv hw]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left (hs hi)]
        exact hc
      rw [ite_eq_right hi]
      split
      · exact he
      exact le_rfl
    _ = T ^ I.card := by rw [prod_ite_mem, univ_inter, prod_const]

theorem mass_witness_le (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (ht : 1 ≤ T) (hc : c ⬝ᵥ c ≤ T) (he : mMass E ≤ T) (I : Finset (Fin g)) (p : ℕ) :
    mass (witness c v w E I p) ≤ (2 * T)^I.card := by
  unfold witness
  rw [mass_slices, mul_pow]
  refine sum_tests_le (pow_nonneg (zero_le_one.trans ht) _) I p _ fun S hs => ?_
  exact mass_liftWord_le hv hw hc he (tests_mem.mp hs).1

end LogRank.Match
