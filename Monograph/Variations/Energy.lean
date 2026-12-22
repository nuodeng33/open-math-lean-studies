module

public import Variations.Subset

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n d M : ℕ} {P : Route K}
  {I : Finset ℕ} {u : ℝ}

/-- This lower bound counts the specified positions only, for arbitrary
subsets of the gates. Other gate degrees and charges are unconstrained. -/
theorem Route.Valid.dual (h : P.Valid b n) (S : Directions K)
    (sub : I ⊆ Finset.range n) (hm : ∀ j ∈ I, P.z j ≤ M)
    (hd : 0 < d) (le : d ≤ M) (hu : 0 ≤ u) :
    2*u*((I.card:ℝ)-d) ≤ (P.paid S I:ℝ)+u^2*(level M-level d+2) := by
  obtain ⟨f,hf,hp⟩ := h.energy_partial S I hm hd le_rfl
  rw [Finset.inter_eq_left.mpr sub] at hp
  have he := hf.dual hd.ne' le u
  let q := (I.card:ℝ) - area (ReverseBounds.total (P.old n) f) - d
  have lin := mul_le_mul_of_nonneg_left (le_max_left q 0) hu
  have sq := sq_nonneg (max q 0 - 2*u)
  change power (ReverseBounds.total (P.old n) f) + (max q 0)^2/2 ≤ (P.paid S I:ℝ) at hp
  unfold q at hp lin sq
  linarith only [hp,lin,sq,he]

theorem Route.Valid.energy (h : P.Valid b n) (S : Directions K)
    (sub : I ⊆ Finset.range n) (hm : ∀ j ∈ I, P.z j ≤ M)
    (hd : 0 < d) (le : d ≤ M) :
    (max ((I.card:ℝ)-d) 0)^2 / (level M-level d+2) ≤
      ∑ j ∈ I, ((P.loss S j:ℝ)+1) := by
  have eq : (P.paid S I:ℝ) = ∑ j ∈ I, ((P.loss S j:ℝ)+1) := by
    unfold Route.paid
    push_cast
    rfl
  rw [←eq]
  let q := level M-level d+2
  have pos : 0 < q := by unfold q;linarith [level_le hd le]
  rcases le_or_gt ((I.card:ℝ)-d) 0 with neg|big
  · rw [max_eq_right neg,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    positivity
  rw [max_eq_left big.le]
  have he := h.dual S sub hm hd le (div_pos big pos).le
  let v := (I.card:ℝ)-d
  have id : v^2/q = 2*(v/q)*v - (v/q)^2*q := by
    field_simp
    ring
  exact id.trans_le (sub_le_iff_le_add.mpr he)

theorem estimate {m r : ℕ} (h : AlgebraicBoundary.NoIdentity m r) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : Route K) (n : ℕ) (p : K[X]),
      n ≤ m ∧ P.Valid (2^m) n ∧ p ∈ P.V n ∧ p.natDegree = r ∧
      AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val) ∧
      r + P.charges n ≤ totalCost n ∧
      ∀ I ⊆ Finset.range n, ∀ d M : ℕ, 0 < d → d ≤ M → (∀ j ∈ I, P.z j ≤ M) →
        (max ((I.card:ℝ)-d) 0)^2 / (level M-level d+2) ≤
          ∑ j ∈ I, ((P.loss ⊤ j:ℝ)+1) := by
  obtain ⟨K,_,_,p,n,V,hn,hist,hp,hd,hi⟩ := (point_of_noIdentity h).history
  obtain ⟨P,hP,rfl⟩ := Route.exists_route hist
  exact ⟨K,inferInstance,inferInstance,P,n,p,hn,hP,hp,hd,hi,hP.charges_le hp hd hi,
    fun _ sub _ _ pos le hm => hP.energy ⊤ sub hm pos le⟩

end
end MultiplicationBudget.Variations
