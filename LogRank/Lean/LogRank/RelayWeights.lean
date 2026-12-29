module

public import LogRank.RelayVote

/-! Each pair of missed patches is paid for by the later patch with its increased weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] {w u : X → ℕ} {A B C : Finset X}

def mass (w : X → ℕ) := ∑ x, w x
def debt (w : X → ℕ) (A : Finset X) (x : X) := if x ∈ A then 0 else w x
def raise (w u : X → ℕ) (A : Finset X) (n : ℕ) (x : X) := w x + n * debt u A x
def together (A B C : Finset X) := vote ![A,B,C]

theorem raised (w u : X → ℕ) (A : Finset X) (n : ℕ) :
    mass (raise w u A n) = mass w + n * mass (debt u A) := by
  simp only [mass,raise,sum_add_distrib,mul_sum]

theorem budget_mono (h : ∀ x, w x ≤ u x) : mass (debt w A) ≤ mass (debt u A) := by
  apply sum_le_sum
  intro x _
  unfold debt
  split <;> simp [h]

theorem order (w : X → ℕ) (A B C : Finset X) (n : ℕ) :
    let v := raise w w A n
    let u := raise v w B n
    n*mass (debt w (together A B C)) ≤ mass (debt v B) + mass (debt u C) := by
  intro v u
  unfold mass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases ht : x ∈ together A B C
  · simp [debt,ht]
  have hab : x ∈ A → x ∈ B → False := fun ha hb =>
    ht (mem_filter.mpr ⟨mem_univ _,2,by
      intro i hi; fin_cases i
      · exact ha
      · exact hb
      · exact (hi rfl).elim⟩)
  have hac : x ∈ A → x ∈ C → False := fun ha hc =>
    ht (mem_filter.mpr ⟨mem_univ _,1,by
      intro i hi; fin_cases i
      · exact ha
      · exact (hi rfl).elim
      · exact hc⟩)
  have hbc : x ∈ B → x ∈ C → False := fun hb hc =>
    ht (mem_filter.mpr ⟨mem_univ _,0,by
      intro i hi; fin_cases i
      · exact (hi rfl).elim
      · exact hb
      · exact hc⟩)
  by_cases ha : x ∈ A
  · simp only [u,v,raise,debt,ite_eq_right ht,ite_eq_right (hab ha),ite_eq_right (hac ha),
      ite_eq_left ha]
    omega
  by_cases hb : x ∈ B
  · simp only [u,v,raise,debt,ite_eq_right ht,ite_eq_right ha,ite_eq_right (hbc hb),ite_eq_left hb]
    omega
  simp only [v,raise,debt,ite_eq_right ht,ite_eq_right ha,ite_eq_right hb]
  omega

end LogRank.Relay
