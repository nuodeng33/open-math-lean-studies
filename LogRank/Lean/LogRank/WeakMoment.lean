module

public import LogRank.SquareRootProtocol

/-! Finite weak second moment to first moment. Removing a minimum
allows ties and uses no integration. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset

variable {X : Type}

/-- If the count above each threshold has the weak square bound,
the first moment of this finite list is at most twice the scale. -/
theorem weak_aux (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (N : ℝ)
    (h : ∀ A : Finset X, ∀ y ∈ A, (∀ x ∈ A, v y ≤ v x) →
      A.card*v y^2 ≤ N) (S : Finset X) :
    (∑ x ∈ S, v x)^2 ≤ 4*N*S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,hmin⟩ := S.exists_min_image v hs
      have ht := h S x hx hmin
      have hvx := hv x
      have hi := ih (S.erase x) (erase_ssubset hx)
      rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr hs),Nat.cast_one,
        sum_erase_eq_sub hx] at hi
      let Z := ∑ i ∈ S, v i
      have hz : 0 ≤ Z := sum_nonneg (fun i _ => hv i)
      have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
      have hc : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
      change (Z-v x)^2 ≤ _ at hi
      change Z^2 ≤ _
      by_contra! hh
      have hlt : 2*S.card*v x < Z := by
        apply lt_of_pow_lt_pow_left₀ 2 hz
        calc
          _ = 4*S.card*(S.card*(v x)^2) := by ring
          _ ≤ 4*S.card*N := by gcongr
          _ < Z^2 := by linarith only [hh]
      have hlt' := mul_lt_mul_of_pos_right hlt (show 0 < Z from
        lt_of_le_of_lt (by positivity : 0 ≤ 2*S.card*v x) hlt)
      nlinarith only [hlt',mul_le_mul_of_nonneg_left hi hp.le,
        mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hh.le),
        mul_nonneg hp.le (sq_nonneg (v x))]
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem weak [Fintype X] (v : X → ℝ) (hv : ∀ x, 0 ≤ v x)
    (h : ∀ A : Finset X, ∀ y ∈ A, (∀ x ∈ A, v y ≤ v x) →
      A.card*v y^2 ≤ Fintype.card X) :
    ∑ x, v x ≤ 2*(Fintype.card X:ℝ) := by
  have hg := weak_aux v hv _ h univ
  rw [card_univ] at hg
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hg]

end LogRank.Correlation
