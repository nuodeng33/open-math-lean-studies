module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Kernel checks for the wrong-sign, pure-label update in O8. The index type
is the initial pure mask. The residual weights may depend on the entire
network. The update of an initially inactive gate uses the same formula
with its own train--gate inner products.
-/

open scoped BigOperators

namespace MAIS.O8PureMask

variable {ι : Type*} [Fintype ι]

noncomputable def active (z : ι → ℝ) : Finset ι :=
  (Finset.univ.filter fun i => 0 < z i)

noncomputable def nextReadout (η A : ℝ) (β z : ι → ℝ) : ℝ :=
  A - η * ∑ j ∈ active z, β j * z j

noncomputable def nextGate (η A g : ℝ) (β z dots : ι → ℝ) : ℝ :=
  g - η * A * ∑ j ∈ active z, β j * dots j

theorem nextGate_le {η A g : ℝ} {β z dots : ι → ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hβ : ∀ j, 0 ≤ β j) (hG : ∀ j, 0 ≤ dots j) :
    nextGate η A g β z dots ≤ g := by
  exact sub_le_self _ (mul_nonneg (mul_nonneg hη hA)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (hG j)))

theorem nextReadout_lower {η B A δ : ℝ} {β z r : ι → ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hβ : ∀ j, 0 ≤ β j) (hmass : ∑ j ∈ active z, β j ≤ 1)
    (hr₀ : ∀ j, 0 ≤ r j) (hrB : ∀ j, r j ≤ B)
    (hinv : ∀ j, z j ≤ r j * (A - δ)) :
    (1 - η * B) * A ≤ nextReadout η A β z := by
  have hgate (j : ι) : z j ≤ B * A :=
    (hinv j).trans ((mul_le_mul_of_nonneg_left (sub_le_self A hδ) (hr₀ j)).trans
      (mul_le_mul_of_nonneg_right (hrB j) hA))
  have hsum : ∑ j ∈ active z, β j * z j ≤ B * A := calc
    _ ≤ ∑ j ∈ active z, β j * (B * A) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgate j) (hβ j)
    _ = (∑ j ∈ active z, β j) * (B * A) := by rw [Finset.sum_mul]
    _ ≤ 1 * (B * A) := mul_le_mul_of_nonneg_right hmass (mul_nonneg hB hA)
    _ = B * A := one_mul _
  have hstep := mul_le_mul_of_nonneg_left hsum hη
  unfold nextReadout
  nlinarith only [hstep]

theorem nextGate_invariant {η A δ g rᵢ : ℝ} {β z r dots : ι → ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hrᵢ : 0 ≤ rᵢ)
    (hβ : ∀ j, 0 ≤ β j) (hr₀ : ∀ j, 0 ≤ r j)
    (hGram : ∀ j, rᵢ * r j ≤ dots j)
    (hz : ∀ j, z j ≤ r j * (A - δ)) (hg : g ≤ rᵢ * (A - δ)) :
    nextGate η A g β z dots ≤ rᵢ * (nextReadout η A β z - δ) := by
  have hj (j : ι) : rᵢ * z j ≤ A * dots j := calc
    _ ≤ rᵢ * (r j * (A - δ)) := mul_le_mul_of_nonneg_left (hz j) hrᵢ
    _ = (rᵢ * r j) * (A - δ) := by ring
    _ ≤ (rᵢ * r j) * A :=
      mul_le_mul_of_nonneg_left (sub_le_self A hδ) (mul_nonneg hrᵢ (hr₀ j))
    _ ≤ dots j * A := mul_le_mul_of_nonneg_right (hGram j) hA
    _ = _ := mul_comm _ _
  have hsum : rᵢ * (∑ j ∈ active z, β j * z j) ≤ A * (∑ j ∈ active z, β j * dots j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ = β j * (rᵢ * z j) := by ring
      _ ≤ β j * (A * dots j) := mul_le_mul_of_nonneg_left (hj j) (hβ j)
      _ = _ := by ring
  have hstep := mul_le_mul_of_nonneg_left hsum hη
  unfold nextGate nextReadout
  nlinarith only [hg, hstep]

/-- A gate which is nonincreasing and loses at least `d` at each strictly
active step must be off by any budget with `K * d ≥ z 0`. -/
theorem nonpos_at_of_uniform_drop {z : ℕ → ℝ} {K : ℕ} {d : ℝ}
    (hmono : ∀ k, z (k + 1) ≤ z k)
    (hstep : ∀ k, 0 < z k → z (k + 1) ≤ z k - d)
    (hbudget : z 0 ≤ (K : ℝ) * d) : z K ≤ 0 := by
  have hbound (k : ℕ) (hk : 0 < z k) : z k ≤ z 0 - (k : ℝ) * d := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hprev := lt_of_lt_of_le hk (hmono k)
        push_cast
        linarith only [ih hprev, hstep k hprev]
  by_contra! hpos
  linarith only [hbound K hpos, hbudget, hpos]

/-- With a sufficiently large step, a negative live neuron at zero
diversity cannot keep both its negative readout and an active datum.
Here `d` is the datum's squared norm, `h = η * β i`, and the two
strict residual inequalities follow by retaining datum `i` in the sums. -/
theorem no_negative_live_survivor {A z h d : ℝ} (hA : 0 < A) (hh : 0 ≤ h)
    (hlarge : 1 ≤ h ^ 2 * d) (hreadout : h * z < A) (hgate : h * A * d < z) :
    False := by
  have hhpos : 0 < h := lt_of_le_of_ne hh (by
    intro he
    subst h
    norm_num at hlarge)
  have h₁ : h ^ 2 * d * A < h * z := by
    calc
      h ^ 2 * d * A = h * (h * A * d) := by ring
      _ < h * z := mul_lt_mul_of_pos_left hgate hhpos
  have h₂ : A ≤ h ^ 2 * d * A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlarge hA.le
  exact (not_lt_of_ge h₂) (h₁.trans hreadout)



#print axioms nextGate_le
#print axioms nextReadout_lower
#print axioms nextGate_invariant
#print axioms nonpos_at_of_uniform_drop
#print axioms no_negative_live_survivor

end MAIS.O8PureMask
