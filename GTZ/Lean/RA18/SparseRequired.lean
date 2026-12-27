module

public import RA18.SparseRequiredSpectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior dimensions for arbitrary deletions, including an exact sign obstruction for each pair. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι]

theorem Minimum.nonpositive_bound (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hr : 1 ≤ m) {U : Frame r m} (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) : m < I.card := by
  obtain ⟨Q⟩ := Universal.exists_data hm ht
  exact Q.nonpositive_bound hr hu hn

/-- As long as one row is removed, the full exterior of a deletion of
size p has a positive subspace of dimension at least r-p+1. At the
threshold, one tight selection is effective at every deleted label. -/
theorem Minimum.deletion (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hp : 1 ≤ I.card) :
    ∃ (k : ℕ) (V : Frame r k), Function.Injective V.mulVec ∧
      (∀ z, z ≠ 0 → 0 < gap A w Iᶜ (V *ᵥ z)) ∧
      r < k + I.card ∧ (k + I.card = r+1 → ∃ S, ∀ i ∈ I, Effective A w S i) := by
  obtain ⟨m,k,U,V,he,hu,hv,hn,hs⟩ := Universal.split A w Iᶜ
  have hh : m < I.card := by
    rcases m.eq_zero_or_pos with h|h
    · omega
    exact hm.nonpositive_bound ht h hu hn
  refine ⟨k,V,hv,hs,by omega,fun hc => ?_⟩
  obtain ⟨S,_,_,h,_⟩ := Universal.required hm ht (by omega) hu hn
  exact ⟨S,h⟩

theorem Minimum.drop_one (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (i : ι) (x : Fin r → ℝ) (hx : x ≠ 0) : 0 < gap A w ({i} : Finset ι)ᶜ x := by
  by_contra! hn
  obtain ⟨U,hu,h,_⟩ := Universal.direction hx hn
  have hh := hm.nonpositive_bound ht (by decide : 1 ≤ 1) hu h
  simp at hh

theorem Minimum.drop_pair (hm : Minimum A w) (ht : ∑ i, w i < 1)
    {i j : ι} (hij : i ≠ j)
    (hn : ¬ ∃ S, Effective A w S i ∧ Effective A w S j)
    (x : Fin r → ℝ) (hx : x ≠ 0) : 0 < gap A w ({i,j} : Finset ι)ᶜ x := by
  by_contra! hh
  obtain ⟨S,_,h₁,h₂,_⟩ := Universal.pair hm ht hij hx hh
  exact hn ⟨S,h₁,h₂⟩

end RA18.Weight
