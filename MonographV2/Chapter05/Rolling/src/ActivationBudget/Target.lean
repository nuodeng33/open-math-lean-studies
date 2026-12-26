module

public import ActivationBudget.BudgetPrice

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset MeasureTheory ActivationGrowth ActivationGeometry
open scoped ENNReal
noncomputable section

def pointCover (S : Finset ℕ) : Set ℝ :=
  ⋃ z ∈ S, Set.Icc (logTwo z-2) (logTwo z)

def dispersion (S : Finset ℕ) : ℝ := volume.real (pointCover S)

def targetCosts (P : Finset ℕ) (t : ℝ) : Finset ℝ := by
  classical
  exact insert (2*t) (P.powerset.image fun S => dispersion S+8*t*(1-(S.card:ℝ)/P.card))

/-- Exact minimum over the original subsets, including the cap 2t. -/
def target (P : Finset ℕ) (t : ℝ) : ℝ :=
  (targetCosts P t).min' (by
    classical
    unfold targetCosts
    exact insert_nonempty _ _)

lemma target_le_subset (P S : Finset ℕ) (t : ℝ) (hS : S ⊆ P) :
    target P t ≤ dispersion S+8*t*(1-(S.card:ℝ)/P.card) := by
  classical
  apply min'_le
  apply mem_insert_of_mem
  exact mem_image_of_mem _ (mem_powerset.mpr hS)

lemma logTwo_pow_mul (M : ℝ) (hM : 0 < M) (k : ℕ) :
    logTwo ((2:ℝ)^k*M) = k + logTwo M := by
  unfold logTwo
  rw [Real.log_mul (by positivity : (2:ℝ)^k ≠ 0) hM.ne',Real.log_pow]
  have h : Real.log 2 ≠ 0 := by linarith [log_two_bounds.1]
  field_simp

lemma short_contained_of_not_remote {U H : Finset ℕ} {k : ℕ}
    (hk : k ∈ U) (hn : k ∉ realRemote U H) :
    shortClosed k ⊆ wideClosed H := by
  classical
  by_cases hH : k ∈ H
  · intro y hy
    change (k:ℝ)-2 ≤ y ∧ y ≤ (k:ℝ)+1 at hy
    simp only [wideClosed,Set.mem_iUnion,Set.mem_Icc]
    exact ⟨k,hH,by linarith [hy.1],by linarith [hy.2]⟩
  · by_contra h
    exact hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,hH⟩,h⟩)

/-- The subset S really has all short log intervals in the translate
of the original thick wide-interval union. -/
lemma dispersion_bound (S U H : Finset ℕ) (M : ℝ) (idx : ℕ → ℕ)
    (hM : 0 < M)
    (hb : ∀ z ∈ S, idx z ∈ U ∧ idx z ∉ realRemote U H ∧
      (2:ℝ)^(idx z)*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(idx z+1)*M) :
    dispersion S ≤ length H := by
  have hlog : ∀ z ∈ S, ((idx z:ℝ)+logTwo M ≤ logTwo z) ∧
      logTwo z ≤ (idx z:ℝ)+1+logTwo M := by
    intro z hz
    obtain ⟨_,_,hlo,hhi⟩ := hb z hz
    have hp : 0 < (2:ℝ)^(idx z)*M := by positivity
    have hz0 : 0 < (z:ℝ) := hp.trans_le hlo
    have h₂ := Real.log_le_log hp hlo
    have h₃ := Real.log_le_log hz0 hhi.le
    have hd : 0 < Real.log 2 := by linarith [log_two_bounds.1]
    have h₄ := div_le_div_of_nonneg_right h₂ hd.le
    have h₅ := div_le_div_of_nonneg_right h₃ hd.le
    change logTwo ((2:ℝ)^(idx z)*M) ≤ logTwo z at h₄
    change logTwo z ≤ logTwo ((2:ℝ)^(idx z+1)*M) at h₅
    rw [logTwo_pow_mul M hM] at h₄ h₅
    exact ⟨h₄,by push_cast at h₅; exact h₅⟩
  have hs : pointCover S ⊆ (fun y : ℝ => y + (-logTwo M)) ⁻¹' wideClosed H := by
    intro y hy
    simp only [pointCover,Set.mem_iUnion,Set.mem_Icc] at hy
    obtain ⟨z,hz,hlo,hhi⟩ := hy
    have h := hlog z hz
    have hshort : y + (-logTwo M) ∈ shortClosed (idx z) := by
      change (idx z:ℝ)-2 ≤ y + (-logTwo M) ∧ y + (-logTwo M) ≤ (idx z:ℝ)+1
      constructor <;> linarith [h.1,h.2]
    exact short_contained_of_not_remote (hb z hz).1 (hb z hz).2.1 hshort
  have hm : volume ((fun y : ℝ => y + (-logTwo M)) ⁻¹' wideClosed H) =
      volume (wideClosed H) := measure_preimage_add_right _ _ _
  have hn : volume ((fun y : ℝ => y + (-logTwo M)) ⁻¹' wideClosed H) ≠ ∞ := by
    rw [hm,closed_volume]
    simp
  have hd := measureReal_mono (μ:=volume) hs hn
  simp only [measureReal_def,hm] at hd
  exact hd

/-- Finite point model: a supplied bucket partition of the points above M;
the actual dyadic bounds are explicit, while the small-point count comes
from the earlier block exposure and is not assumed proved by this package. -/
def above (P : Finset ℕ) (M : ℝ) : Finset ℕ := P.filter fun z => M < (z:ℝ)
def bucket (P : Finset ℕ) (M : ℝ) (idx : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (above P M).filter fun z => idx z = k

def kept (P U H : Finset ℕ) (M : ℝ) (idx : ℕ → ℕ) : Finset ℕ :=
  (above P M).filter fun z => idx z ∉ realRemote U H

lemma kept_subset (P U H : Finset ℕ) (M : ℝ) (idx : ℕ → ℕ) :
    kept P U H M idx ⊆ P :=
  fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1

lemma loss_card (P U H : Finset ℕ) (M : ℝ) (idx : ℕ → ℕ) :
    (P \ kept P U H M idx).card ≤ (P \ above P M).card +
      ∑ k ∈ realRemote U H, (bucket P M idx k).card := by
  classical
  let R := realRemote U H
  have hsub : P \ kept P U H M idx ⊆ (P \ above P M) ∪ R.biUnion (bucket P M idx) := by
    intro z hz
    obtain ⟨hP,hnot⟩ := mem_sdiff.mp hz
    by_cases ha : z ∈ above P M
    · have hr : idx z ∈ R := by
        by_contra h
        exact hnot (mem_filter.mpr ⟨ha,h⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨idx z,hr,mem_filter.mpr ⟨ha,rfl⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hP,ha⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

theorem target_bound (P U H : Finset ℕ) (M t a : ℝ) (idx : ℕ → ℕ) (j : ℕ)
    (hM : 0 < M) (ht : 0 < t) (hP : 0 < (P.card:ℝ))
    (hblock : ((P \ above P M).card:ℝ) ≤ 2*j*a)
    (ha : a ≤ 2*P.card/t)
    (hb : ∀ z ∈ above P M, idx z ∈ U ∧
      (2:ℝ)^(idx z)*M ≤ z ∧ (z:ℝ) < (2:ℝ)^(idx z+1)*M) :
    target P t ≤ length H + 8*(∑ k ∈ realRemote U H, t*((bucket P M idx k).card:ℝ)/P.card) + 32*j := by
  let S := kept P U H M idx
  let R := realRemote U H
  have hS : S ⊆ P := kept_subset P U H M idx
  have hd := dispersion_bound S U H M idx hM (fun z hz => by
    obtain ⟨hza,hn⟩ := mem_filter.mp hz
    obtain ⟨hk,hlo,hhi⟩ := hb z hza
    exact ⟨hk,hn,hlo,hhi⟩)
  have hl := loss_card P U H M idx
  have hcard := card_sdiff_add_card_eq_card hS
  have hl' : ((P \ S).card:ℝ) ≤ ((P \ above P M).card:ℝ) +
      ∑ k ∈ R, ((bucket P M idx k).card:ℝ) := by exact_mod_cast hl
  have hc' : ((P \ S).card:ℝ)+(S.card:ℝ) = P.card := by exact_mod_cast hcard
  have hx : (P.card:ℝ)-(S.card:ℝ) ≤ 2*j*a + ∑ k ∈ R, ((bucket P M idx k).card:ℝ) := by
    linarith
  have hterm : 8*t*(1-(S.card:ℝ)/P.card) ≤ 8*t/P.card*
      (2*j*a + ∑ k ∈ R, ((bucket P M idx k).card:ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8*t/P.card)
    calc
      _ = (8*t/P.card)*((P.card:ℝ)-(S.card:ℝ)) := by field_simp
      _ ≤ _ := hm
  have hsmall : 8*t/P.card*(2*j*a) ≤ 32*j := by
    have hmul := (le_div_iff₀ ht).mp ha
    have hh : (8*t)*(2*j*a) ≤ (32*j)*(P.card:ℝ) := by
      nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (sub_nonneg.mpr hmul)]
    calc
      _ = ((8*t)*(2*j*a))/P.card := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hh
  have hsum : (8*t/P.card)*(∑ k ∈ R, ((bucket P M idx k).card:ℝ)) =
      8*(∑ k ∈ R, t*((bucket P M idx k).card:ℝ)/P.card) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  rw [mul_add,hsum] at hterm
  exact (target_le_subset P S t hS).trans (by linarith)

end
end MultiplicationBudget.ActivationBudget
