module

public import TensorFrontiers.TR19.Small.Diagonal

/-! A finite arithmetic test separating the dimension and parity bounds
from two short exceptional families. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

def Covered (a b c : ℕ) : Prop :=
  a * b ≤ score a b c ∨
  (∃ j : Fin a, c = j.val + 1 + b - 2 ∧ c.choose (b - 1) % 2 = 1 ∧
    a * b ≤ score a b c + (a - j.val)) ∨
  (a = 5 ∧ b = 5 ∧ (c = 5 ∨ c = 6)) ∨ (b = 6 ∧ c = 6 ∧ 3 ≤ a ∧ a ≤ 6)

instance (a b c : ℕ) : Decidable (Covered a b c) := by
  unfold Covered
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem finite_test :
    ∀ i j k : Fin 9, 2 ≤ i.val → i.val ≤ j.val → j.val ≤ k.val →
      Covered i.val j.val k.val ∧ 0 < score i.val j.val k.val := by decide +kernel

theorem classify (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 8) :
    Covered a b c ∧ 0 < score a b c :=
  finite_test ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha hab hbc

theorem axis_cap {A : Table a b c} (h : Feasible A) (i : Fin a) :
    matSq (A i) ≤ (b : ℝ) := by
  have hs : slice A (Pi.single i 1) = A i := by
    simp [slice, Pi.single_apply, ite_smul]
  have he := h (Pi.single i 1)
  rw [hs, ← dot_self (Pi.single i (1 : ℝ)), single_one_dotProduct,
    Pi.single_eq_same] at he
  exact (matSq_le he).trans_eq (mul_one _)

theorem basic_cap {A : Table a b c} (h : Feasible A) : mass A ≤ (a : ℝ) * b := by
  have h' : mass A ≤ ∑ _ : Fin a, (b : ℝ) :=
    Finset.sum_le_sum (fun i _ => axis_cap h i)
  simpa using h'

theorem tail_cap {A : Table a b c} (h : Feasible A) (hd : Diagonal A)
    (j : Fin a) (hj : matSq (A j) ≤ (b : ℝ) - 1) :
    mass A ≤ (a : ℝ) * b - (a - j.val : ℕ) := by
  have h' : mass A ≤ ∑ i : Fin a, ((b : ℝ) - if j ≤ i then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hi
      exact (hd.sorted hi).trans hj
    simpa using axis_cap h i
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at h'
  have eq : Finset.univ.filter (fun i : Fin a => j ≤ i) = Finset.Ici j := by
    ext; simp
  simpa [eq,Fin.card_Ici] using h'

end TensorFrontiers.TR19.Small
