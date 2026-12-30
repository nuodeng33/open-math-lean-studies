module

public import LogRank.PhotonProject
public import LogRank.PhotonScalar
public import LogRank.PhotonSpectrum

/-! Relative entropy cannot increase under a two-outcome projective measurement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}

private def binary (p : ℝ) (i : Bool) : ℝ := if i then p else 1 - p

private theorem binary_nn {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (i : Bool) : 0 ≤ binary p i := by
  cases i
  · exact sub_nonneg.mpr hp.2
  exact hp.1

private theorem binary_total (p : ℝ) : ∑ i, binary p i = 1 := by
  rw [Fintype.sum_bool]
  change p + (1 - p) = 1
  rw [add_comm,sub_add_cancel]

/-- The two outcome probabilities can lie on the boundary. The support
hypothesis ensures that every outcome with positive mass has a positive reference. -/
theorem measured (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1)
    (h : ∃ c : ℝ, (c • B - A).PosSemidef) (V : View A) (W : View B)
    (P : Matrix I I ℝ) (hs : Pᵀ = P) (hi : P * P = P) :
    let p := (A * P).trace
    let q := (B * P).trace
    p * log (p / q) + (1-p) * log ((1-p)/(1-q)) ≤ V.val - (A * logOp W).trace := by
  intro p q
  have hn : ∀ i, 0 < binary p i → 0 < binary q i := by
    intro i
    cases i
    · exact complement_support hb hta htb h P hs hi
    exact trace_support hb h P hs hi
  have hc := scalar (lhs V W) (rhs V W) (binary p) (binary q)
    (lhs_nn V W) (rhs_nn V W) (binary_nn (trace_probability ha hta P hs hi))
    (binary_nn (trace_probability hb htb P hs hi)) ((sum_lhs V W).trans hta)
    (binary_total p) (support V W h) hn (fun t ht => by
      obtain ⟨H,hH⟩ := project_test ha hb hta htb P hs hi t ht
      rw [Fintype.sum_bool]
      exact hH.trans_le (variational V W H t ht))
  rw [Fintype.sum_bool,cross_log V W h] at hc
  exact hc

end LogRank.Photon
