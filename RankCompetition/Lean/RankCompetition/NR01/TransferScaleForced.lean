module

public import RankCompetition.NR01.TransferOddLinks

/-! A sum of arbitrary nonnegative reals with negative conjugate
needs at least one positive summand without a positive conjugate.
The summands themselves need not belong to the cyclotomic field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n k : ℕ} {a b c d s : ℝ}

def Positive (n k : ℕ) (a : ℝ) := ∃ t, 0 < t ∧ Rel n k a t

lemma Positive.join (ha : Positive n k (s*(a*b))) (hc : Positive n k (s*(c*b)))
    (hd : Positive n k (s*(c*d))) : Positive n k (s*(a*d)) := by
  obtain ⟨x,hx,h⟩ := ha
  obtain ⟨y,hy,g⟩ := hc
  obtain ⟨z,hz,t⟩ := hd
  refine ⟨x*z/y,div_pos (mul_pos hx hz) hy,Rel.cancel ?_ g hy.ne'⟩
  rw [div_mul_cancel₀ _ hy.ne',
    show s*(a*d)*(s*(c*b))=s*(a*b)*(s*(c*d)) by ring]
  exact h.mul t

lemma unforced {I : Type*} [Fintype I] (hn : 0 < n) (hk : Nat.Coprime k n)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (h : Rel n k a b)
    (he : a = ∑ i, f i) (hb : b < 0) : ∃ i, 0 < f i ∧ ¬Positive n k (f i) := by
  by_contra! hh
  have ht (i) : ∃ t, 0 ≤ t ∧ Rel n k (f i) t := by
    rcases (hf i).eq_or_lt with he'|hp
    · refine ⟨0,le_rfl,?_⟩
      rw [← he']
      exact ⟨0,1,by simp,by simp,by simp⟩
    obtain ⟨t,ht,hr⟩ := hh i hp
    exact ⟨t,ht.le,hr⟩
  choose t ht hr using ht
  have hb' := h.transfer (Rel.sum univ (fun i _ => hr i)) hn hk he
  exact hb.not_ge (hb'.symm ▸ sum_nonneg (fun i _ => ht i))

end RankCompetition.NR01.Transfer.Scale
