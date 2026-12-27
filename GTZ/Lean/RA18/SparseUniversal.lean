module

public import RA18.SparseUniversalEnergy
public import RA18.SparseUniversalCap
public import RA18.SparseIndexTwo
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exterior of every rank-sized set has a positive two-plane, without any independence or contact assumption. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι]

namespace Data
variable (Q : Data A w)

theorem total (hc : I.card = r) :
    (∑ S, Q.p S * sq (fun i : I => Q.b i.val S)) =
      ((r:ℝ)-∑ i, w i) + ∑ S, Q.p S * sq (fun j : ↥Iᶜ => Q.q j.val S) := by
  simp only [sq,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset ↥Iᶜ))]
  simp_rw [Q.b_sq,Q.q_sq]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,hc,nsmul_eq_mul,mul_one,
    show (∑ i : I, w i.val) = ∑ i ∈ I, w i from sum_attach I w,
    show (∑ j : ↥Iᶜ, w j.val) = ∑ j ∈ Iᶜ, w j from sum_attach Iᶜ w,
    ← sum_add_sum_compl I w]
  ring

include Q in
theorem failed (hc : I.card = r) (hi : ¬ Wins A w I) : Index.Two (gap A w Iᶜ) := by
  by_contra hn
  rw [show gap A w Iᶜ = _ from funext (Q.slack I)] at hn
  obtain ⟨u,hu,hs⟩ := contract ((Fintype.card_coe I).trans hc) (Q.inject I) (Q.grows hc) hn
  have hp := sum_le_sum (s := univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (projected hu hs (Q.relation I S)) (Q.cert.nonneg S))
  simp only [mul_add,sum_add_distrib] at hp
  rw [Q.total hc] at hp
  linarith only [hp,Q.cap hc hi hu,Q.budget]

end Data

end RA18.Weight.Universal

namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

/-- Tight and failed selections alike force two strictly positive directions
in the same exterior subspace. No restriction on the rank of the selection. -/
theorem Minimum.universal_two (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = r) : Index.Two (gap A w Iᶜ) := by
  by_cases hi : Wins A w I
  · exact hm.exterior_two ht hc hi
  obtain ⟨Q⟩ := Universal.exists_data hm ht
  exact Q.failed hc hi

theorem Minimum.balanced_two (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 2*r) (hc : I.card = r) : Index.Two (gap A w I) := by
  have hh : Iᶜ.card = r := by rw [card_compl,hn,hc];omega
  simpa using hm.universal_two ht hh

end RA18.Weight
