module

public import TR03.ClipPlane
public import TR03.Budget
public import TR03.Tail
import Mathlib.Tactic.Linarith

/-! Diagonal equalization on any subset, preserving the remaining entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}


omit [Fintype ι] [DecidableEq ι] in
private theorem sides {S : Finset ι} (hS : S.Nonempty) {c : ℝ}
    (hs : ∑ i ∈ S, l i = (S.card : ℝ) * c) :
    ∃ i ∈ S, ∃ j ∈ S, l i ≤ c ∧ c ≤ l j := by
  have he : ∑ i ∈ S, l i = ∑ _i ∈ S, c := by rw [hs,sum_const,nsmul_eq_mul]
  have hi : ∃ i ∈ S, l i ≤ c := by
    by_contra! h
    exact (sum_lt_sum_of_nonempty hS h).ne he.symm
  have hj : ∃ j ∈ S, c ≤ l j := by
    by_contra! h
    exact (sum_lt_sum_of_nonempty hS h).ne he
  obtain ⟨i,h₁,h₂⟩ := hi
  obtain ⟨j,h₃,h₄⟩ := hj
  exact ⟨i,h₁,j,h₃,h₂,h₄⟩

private theorem equal_aux (V : Ortho ι) (S : Finset ι) {c : ℝ}
    (hs : ∑ i ∈ S, gram l V i i = (S.card : ℝ) * c) :
    ∃ W : Ortho ι, (∀ i ∈ S, gram l W i i = c) ∧
      ∀ i ∉ S, gram l W i i = gram l V i i := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨V,by simp [hS],fun _ _ => rfl⟩
    obtain ⟨i,hi,j,hj,h₁,h₂⟩ := sides (l := fun z => gram l V z z) hS hs
    have step : ∃ W : Ortho ι, gram l W i i = c ∧ ∀ z ∉ S, gram l W z z = gram l V z z := by
      by_cases hij : i = j
      · subst j
        exact ⟨V,le_antisymm h₁ h₂,fun _ _ => rfl⟩
      obtain ⟨W,hw,h₀⟩ := balance l V hij h₁ h₂
      exact ⟨W,hw,fun z hz => h₀ z (ne_of_mem_of_not_mem hi hz).symm
        (ne_of_mem_of_not_mem hj hz).symm⟩
    obtain ⟨W,hw,h₀⟩ := step
    have ht : ∑ z, gram l W z z = ∑ z, gram l V z z :=
      (gram_trace l W).trans (gram_trace l V).symm
    have he : ∑ z ∈ Sᶜ, gram l W z z = ∑ z ∈ Sᶜ, gram l V z z :=
      sum_congr rfl fun z hz => h₀ z (mem_compl.mp hz)
    rw [← sum_add_sum_compl S,← sum_add_sum_compl S (fun z => gram l V z z),he,hs] at ht
    have hh : ∑ z ∈ S.erase i, gram l W z z = ((S.erase i).card : ℝ) * c := by
      rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr hS),Nat.cast_one]
      rw [← sum_erase_add _ _ hi,hw] at ht
      linarith only [ht]
    obtain ⟨U,hu,hv⟩ := ih (S.erase i) (erase_ssubset hi) W hh
    refine ⟨U,?_,fun z hz =>
      (hv z fun hz' => hz (mem_erase.mp hz').2).trans (h₀ z hz)⟩
    intro z hz
    by_cases hi' : z = i
    · subst z
      exact (hv _ (notMem_erase _ _)).trans hw
    exact hu z (mem_erase.mpr ⟨hi',hz⟩)

theorem equalize (l : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    ∃ W : Ortho ι, ∀ i ∈ S, gram l W i i = (∑ i ∈ S, l i) / S.card := by
  refine (equal_aux (l := l) 1 S (c := (∑ i ∈ S, l i) / S.card) ?_).imp fun W hw => hw.1
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  rw [gram_one,mul_div_cancel₀ _ hc]
  simp

end TR03.Clip
