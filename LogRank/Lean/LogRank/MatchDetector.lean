module

public import LogRank.MatchMatrix

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L J : Type} {g : ℕ}

abbrev Letter (H L J : Type) := J ⊕ (H × L)
abbrev Output (H L J : Type) (g : ℕ) := Finset (Fin g) × (Fin g → Letter H L J)

def fire (Q : Matrix J (H × L) ℝ) (u : Letter H L J) (x : H × L) : ℝ :=
  Sum.elim (fun j => Q j x) (fun _ => 0) u

open scoped Classical in
def pass (u : Letter H L J) (x : H × L) : ℝ :=
  Sum.elim (fun _ => 0) (fun b => if b = x then 1 else 0) u

def tests (I : Finset (Fin g)) (p : ℕ) := I.powerset.filter fun S => p ≤ S.card
def missed (I : Finset (Fin g)) (p : ℕ) := I.powerset.filter fun S => ¬p ≤ S.card

theorem tests_mem {I S : Finset (Fin g)} {p : ℕ} :
    S ∈ tests I p ↔ S ⊆ I ∧ p ≤ S.card := by
  simp [tests]

theorem missed_mem {I S : Finset (Fin g)} {p : ℕ} :
    S ∈ missed I p ↔ S ⊆ I ∧ S.card < p := by
  simp [missed]

def rawTest (Q : Matrix J (H × L) ℝ) (S : Finset (Fin g))
    (u : Fin g → Letter H L J) : Tensor H L g :=
  fun z => ∏ i, if i ∈ S then fire Q (u i) (z.1 i,z.2 i) else pass (u i) (z.1 i,z.2 i)

/-- Test all prescribed submatchings at least as large as the threshold.
    Every untested letter is carried to the output. -/
def detector (Q : Matrix J (H × L) ℝ) (I : Finset (Fin g)) (p : ℕ) :
    Matrix (Output H L J g) (Words H L g) ℝ :=
  Matrix.of fun a z => if a.1 ∈ tests I p then sym (rawTest Q a.1 a.2) z else 0

def reply (Q : Matrix J (H × L) ℝ) [Fintype H] [Fintype L] (v : H → ℝ) (w : L → ℝ)
    (S : Finset (Fin g)) (u : Fin g → Letter H L J) : ℝ :=
  ∏ i, if i ∈ S then Sum.elim (Q *ᵥ pair v w) (fun _ => 0) (u i)
       else Sum.elim (fun _ => 0) (pair v w) (u i)

variable [Fintype H] [Fintype L]

theorem sum_products (f : Fin g → (H × L) → ℝ) :
    (∑ z : Words H L g, ∏ i, f i (z.1 i,z.2 i)) = ∏ i, ∑ z, f i z := by
  rw [Fintype.prod_sum]
  exact (Equiv.sum_comp
    (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => H) (fun _ => L))
    (fun z => ∏ i, f i (z.1 i,z.2 i))).symm

theorem fire_pair (Q : Matrix J (H × L) ℝ) (v : H → ℝ) (w : L → ℝ)
    (u : Letter H L J) :
    (∑ z, fire Q u z * pair v w z) = Sum.elim (Q *ᵥ pair v w) (fun _ => 0) u := by
  cases u with
  | inl j => rfl
  | inr z => simp [fire]

theorem pass_pair (v : H → ℝ) (w : L → ℝ) (u : Letter H L J) :
    (∑ z, pass u z * pair v w z) = Sum.elim (fun _ => 0) (pair v w) u := by
  classical
  cases u with
  | inl j => simp [pass]
  | inr z => simp [pass, ite_mul]

theorem rawTest_read (Q : Matrix J (H × L) ℝ) (v : H → ℝ) (w : L → ℝ)
    (S : Finset (Fin g)) (u : Fin g → Letter H L J) :
    rawTest Q S u ⬝ᵥ pure v w g = reply Q v w S u := by
  let f (i : Fin g) (z : H × L) :=
    (if i ∈ S then fire Q (u i) z else pass (u i) z) * pair v w z
  rw [dotProduct]
  simp only [rawTest, pure, ← prod_mul_distrib]
  change (∑ z : Words H L g, ∏ i, f i (z.1 i,z.2 i)) = _
  rw [sum_products, reply]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [f, hi, ite_true] using fire_pair Q v w (u i)
  simpa only [f, hi, ite_false] using pass_pair v w (u i)

theorem detector_read (Q : Matrix J (H × L) ℝ) (v : H → ℝ) (w : L → ℝ)
    (I : Finset (Fin g)) (p : ℕ) (S : Finset (Fin g)) (u : Fin g → Letter H L J) :
    (detector Q I p *ᵥ pure v w g) (S,u) =
      if S ∈ tests I p then reply Q v w S u else 0 := by
  by_cases hs : S ∈ tests I p
  · rw [ite_eq_left hs]
    have h : detector Q I p (S,u) = sym (rawTest Q S u) := by
      funext z
      simp [detector, hs]
    change detector Q I p (S,u) ⬝ᵥ pure v w g = _
    rw [h, sym_pair, sym_pure, rawTest_read]
  rw [ite_eq_right hs]
  simp [mulVec, dotProduct, detector, hs]

end LogRank.Match
