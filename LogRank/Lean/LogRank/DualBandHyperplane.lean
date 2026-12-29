module

public import LogRank.DualBandCommon

/-! One functional on four coordinates with a uniform correction in the sup norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module
variable [Fintype X] {U V : Submodule ℝ (X → ℝ)} {r s : ℝ} {u : X → Bool}

def Fits (U : Submodule ℝ (X → ℝ)) (u : X → Bool) (r : ℝ) :=
  ∃ v ∈ U, ∀ i, |(if u i then (1:ℝ) else 0) - v i| ≤ r

omit [Fintype X] in
theorem Fails.blocks (h : Fails U u r) (hr : s < r) (hs : Fits U u s) : False := by
  obtain ⟨v,hv,he⟩ := hs
  obtain ⟨i,hi⟩ := h v hv
  exact hr.not_ge (hi.trans (he i))

omit [Fintype X] in
theorem Fits.mono (h : Fits U u r) (hr : r ≤ s) : Fits U u s :=
  let ⟨v,hv,he⟩ := h
  ⟨v,hv,fun i => (he i).trans hr⟩

def bit (w : X → Bool) (i : X) : ℝ := if w i then 1 else 0

omit [Fintype X] in
theorem adjust {L : (X → ℝ) →ₗ[ℝ] ℝ} {e : X → ℝ} {D : ℝ} (he : ∀ i, |e i| ≤ 1)
    (hd : L e = D) (hp : 0 < D) (hw : |L (bit u)| ≤ D*r) : Fits L.ker u r := by
  let t := L (bit u) / D
  have ht : |t| ≤ r := by
    unfold t
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact hw
  refine ⟨bit u - t • e, LinearMap.mem_ker.mpr ?_,fun i => ?_⟩
  · unfold t
    rw [map_sub,map_smul,smul_eq_mul,hd,div_mul_cancel₀ _ hp.ne',sub_self]
  change |bit u i - (bit u i-t*e i)| ≤ r
  rw [sub_sub_cancel,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (he i)).trans ht

theorem proper {L : (X → ℝ) →ₗ[ℝ] ℝ} {e : X → ℝ}
    (he : L e ≠ 0) : finrank ℝ L.ker < Fintype.card X := by
  have hh : L.ker < ⊤ := lt_of_le_not_ge le_top fun h => he (LinearMap.mem_ker.mp (h trivial))
  simpa using Submodule.finrank_lt_finrank_of_lt hh

end LogRank.DualBand
