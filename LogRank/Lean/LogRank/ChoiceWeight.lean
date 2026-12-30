module

public import LogRank.ChoiceWeightAverage

/-! Every bad coordinate consumes entropy in proportion to the trace.
Averaging all children preserves that trace throughout the induction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceWeight

open Finset Matrix Angle StatePick SlotEntropy PairLaw Real
open scoped Classical

variable {X D I : Type} {m k : ℕ} [Fintype I] [Fintype D] [Nonempty D]
    {M : ℝ}

variable {α : Matrix (Fin m → D) I ℝ} {q r : Fin m}

omit [Nonempty D] in
/-- At trace zero the claimed lower bound follows from nonnegativity,
without needing a positive-trace reindexing. -/
theorem error_floor (hq : ¬ Easy M α q) :
    total α / 16384 ≤ SlotSmooth.error M α (child α q) := by
  by_cases h : 0 < total α
  · by_contra! hl
    exact hq ⟨id,fun _ => rfl,h,hl.le⟩
  exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by norm_num)).trans
    (PairLaw.nn_of fun _ => mass_nn _)

theorem gain (hM : 4 ≤ log M) (hp : 32768 ≤ M) (hq : ¬ Easy M α q) :
    log M * total α ≤ 2^17 *
      (mean (fun d => (spectrum (child α q d)).val) - (spectrum α).val) := by
  have hpos : 0 < M := by linarith only [hp]
  have hlog : 0 < log M := by linarith only [hM]
  have he := (error_floor hq).trans (average hM hpos (child_mean α q))
  have hh : total α / M ≤ total α / 32768 :=
    div_le_div_of_nonneg_left (total_nonneg α) (by norm_num) hp
  have h₁ : total α / 32768 ≤
      4*(mean (fun d => (spectrum (child α q d)).val) - (spectrum α).val) / log M := by
    linarith only [he,hh]
  linarith only [(le_div_iff₀ hlog).mp h₁]

omit [Nonempty D] in
theorem child_bad (hne : r ≠ q) (hr : ¬ Easy M α r) (d : D) :
    ¬ Easy M (child α q d) r := by
  rintro ⟨p,hp,ht,he⟩
  refine hr ⟨fun x => Function.update (p x) q d,?_,ht,he⟩
  intro x
  simp only [Function.update_of_ne hne,hp]

theorem weighted_count (hM : 4 ≤ log M) (hp : 32768 ≤ M)
    (S : Finset (Fin m)) (hu : ∀ i, α i ⬝ᵥ α i ≤ 1)
    (hs : ∀ q ∈ S, ¬ Easy M α q) :
    (S.card:ℝ) * log M * total α ≤ -(2^17) * (spectrum α).val := by
  induction S using Finset.induction_on generalizing α with
  | empty =>
    rw [card_empty,Nat.cast_zero,zero_mul,zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) ((spectrum α).nonpos (total_le hu))
  | @insert q S hq ih =>
    have h₁ := gain hM hp (hs q (mem_insert_self _ _))
    have h₂ := PairLaw.mono fun d : D => ih (α := child α q d)
      (fun i => hu (Function.update i q d)) (fun r hr => child_bad
        (fun h : r = q => hq (h ▸ hr)) (hs r (mem_insert_of_mem hr)) d)
    rw [PairLaw.times,child_total,PairLaw.times] at h₂
    rw [card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]

theorem count (hM : 4 ≤ Real.log M) (hp : 32768 ≤ M)
    (hu : ∀ i, α i ⬝ᵥ α i ≤ 1) (hr : α.rank ≤ 2^k) (hd : 1/32 ≤ total α) :
    ((Finset.univ.filter fun q => ¬ Easy M α q).card:ℝ) * Real.log M ≤ 2^22*(1+(k:ℝ)) := by
  let S := Finset.univ.filter fun q => ¬ Easy M α q
  have h := weighted_count hM hp S hu (fun _ hq => (mem_filter.mp hq).2)
  have hl := (spectrum α).lower (total_le hu) ((density_rank α).trans hr)
  have h₀ : 0 ≤ (S.card:ℝ) * log M := mul_nonneg (by positivity) (by linarith only [hM])
  change (S.card:ℝ) * log M ≤ _
  linarith only [h,hl,mul_le_mul_of_nonneg_left hd h₀]

end LogRank.ChoiceWeight
