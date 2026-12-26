module

public import MeanPair.Top

/-! MEAN-PAIR. Polynomial division at infinity through the constant term. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def adjust (n i : ℕ) (p q A : ℝ[X]) :=
  A + C ((p-q*A).coeff (n+i)) * X^i

def quotient (n : ℕ) (p q : ℝ[X]) :=
  adjust n 0 p q (adjust n 1 p q (adjust n 2 p q (adjust n 3 p q (X^4))))

lemma improved (hq : Top n q) (hi : n+i = k+1) (hi' : i < 4) (ha : Top 4 A)
    (hp : (p-q*A).natDegree ≤ n+i) :
    Top 4 (adjust n i p q A) ∧ (p-q*adjust n i p q A).natDegree ≤ k := by
  refine ⟨ha.plus ((natDegree_C_mul_le ..).trans_lt
    ((natDegree_X_pow _).trans_lt hi')),?_⟩
  let r := p-q*A
  let u := r.coeff (n+i)
  rw [show p-q*adjust n i p q A = r-C u * (q*X^i) by unfold r u adjust; ring]
  apply reduce_row
  · have hm : (C u*(q*X^i)).natDegree ≤ n+i :=
      (natDegree_C_mul_le ..).trans
        (natDegree_mul_le.trans (Nat.add_le_add hq.cap (natDegree_X_pow _).le))
    exact (natDegree_sub_le ..).trans ((max_le hp hm).trans_eq hi)
  rw [←hi,coeff_sub,coeff_C_mul,coeff_mul_X_pow,hq.coeff,mul_one]
  exact sub_self _

lemma div_four (hp : Top (n+4) p) (hq : Top n q) (hn : 0 < n) :
    Top 4 (quotient n p q) ∧ (p-q*quotient n p q).natDegree ≤ n-1 := by
  have hm : Top 4 (X^4) := .of_monic (monic_X_pow _) (natDegree_X_pow _)
  have hu : (p-q*X^4).natDegree ≤ n+3 :=
    reduce_row ((natDegree_sub_le ..).trans (max_le hp.cap (hq.mul hm).cap))
      (by rw [coeff_sub,hp.coeff,(hq.mul hm).coeff,sub_self])
  obtain ⟨h₃,h₃'⟩ := improved hq (i := 3) (k := n+2) rfl (by decide) hm hu
  obtain ⟨h₂,h₂'⟩ := improved hq (i := 2) (k := n+1) rfl (by decide) h₃ h₃'
  obtain ⟨h₁,h₁'⟩ := improved hq (i := 1) (k := n) rfl (by decide) h₂ h₂'
  exact improved hq (i := 0) (k := n-1) (by omega) (by decide) h₁ h₁'

lemma div_center (hp : Centered (n+4) p) (hq : Centered n q) (hn : 0 < n) :
    Centered 4 (quotient n p q) := by
  obtain ⟨h,he⟩ := div_four hp.toTop hq.toTop hn
  refine ⟨h,?_⟩
  have h₁ := equal_rows (he.trans_lt (show n-1 < n+4-1 by omega))
  rw [hp.center,hq.toTop.second h hn (by decide),hq.center,zero_add] at h₁
  exact h₁.symm

lemma quotient_unique (hp : Top (n+4) p) (hq : Top n q) (hn : 0 < n)
    (he : (p-q*A).natDegree < n) : quotient n p q = A := by
  by_contra ne
  have h₁ := (div_four hp hq hn).2
  have h₂ := natDegree_sub_le (p-q*A) (p-q*quotient n p q)
  rw [show p-q*A-(p-q*quotient n p q) = q*(quotient n p q-A) by ring,
    natDegree_mul hq.monic.ne_zero (sub_ne_zero.mpr ne),hq.degree] at h₂
  omega

end
end MultiplicationBudget.MeanPair
