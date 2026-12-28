import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

open Finset
namespace OrderWindow

private def flips (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, a < c → c < b → False) → a%2 ≠ b%2

private def inWindows (S T : Finset ℕ) (r e : ℕ) : Prop :=
  ∀ k ∈ T, ∃ n ∈ S, ∃ i : ℕ, e < i ∧ i < r ∧ k = n+i

/-- Appending a larger point only creates one new adjacent pair. -/
private theorem appendFlip {T : Finset ℕ} {p k : ℕ} (hp : p ∈ T)
    (hm : ∀ a ∈ T, a ≤ p) (hk : p < k) (hd : p%2 ≠ k%2)
    (hf : flips T) : flips (insert k T) := by
  intro a ha b hb hab hgap
  have ha' : a ∈ T := by
    rcases mem_insert.mp ha with rfl | h
    · rcases mem_insert.mp hb with rfl | hb'
      · omega
      have := hm b hb'
      omega
    exact h
  rcases mem_insert.mp hb with rfl | hb'
  · have hle := hm a ha'
    have heq : a = p := by
      by_contra h
      exact hgap p (mem_insert_of_mem hp) (by omega) hk
    rwa [heq]
  exact hf a ha' b hb' hab (fun c hc => hgap c (mem_insert_of_mem hc))

/-- The first window contributes every index. Each later window contributes
one new index, with a choice of parity when the window has length at least two. -/
private theorem gatherWindows (S : Finset ℕ) {r e : ℕ} (he : e+1 < r) (hs : S.Nonempty) :
    ∃ T : Finset ℕ, T.card + e + 2 = S.card + r ∧
      (e+2 < r → flips T) ∧ inWindows S T r e := by
  induction S using Finset.induction_on_max with
  | empty => exact (not_nonempty_empty hs).elim
  | insert n S hn ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      refine ⟨Ioo (n+e) (n+r), ?_, ?_, ?_⟩
      · rw [Nat.card_Ioo, card_insert_of_notMem (notMem_empty n), card_empty]
        omega
      · intro _ a ha b hb hab hgap
        obtain ⟨ha₁, _⟩ := mem_Ioo.mp ha
        obtain ⟨_, hb₂⟩ := mem_Ioo.mp hb
        have hadj : ¬ a+1 < b := fun h =>
          hgap (a+1) (mem_Ioo.mpr ⟨by omega, by omega⟩) (by omega) h
        omega
      intro k hk
      obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hk
      exact ⟨n, mem_insert_self _ _, k-n, by omega, by omega, by omega⟩
    obtain ⟨T, hc, hf, hw⟩ := ih hS
    have hT : T.Nonempty := card_pos.mp (by have := card_pos.mpr hS; omega)
    let p := T.max' hT
    have hp : p ∈ T := T.max'_mem hT
    have hm : ∀ a ∈ T, a ≤ p := fun a ha => T.le_max' a ha
    have hlast : p < n+(r-1) := by
      obtain ⟨m, hm', i, _, hi, hpi⟩ := hw p hp
      have := hn m hm'
      omega
    have chooseIndex : ∃ i : ℕ, e < i ∧ i < r ∧ p < n+i ∧
        (e+2 < r → p%2 ≠ (n+i)%2) := by
      by_cases h : e+2 < r ∧ p%2 = (n+(r-1))%2
      · exact ⟨r-2, by omega, by omega, by omega, by omega⟩
      exact ⟨r-1, by omega, by omega, hlast, by omega⟩
    obtain ⟨i, hi, hir, hpi, hpar⟩ := chooseIndex
    have hnew : n+i ∉ T := fun h => (not_le.mpr hpi) (hm _ h)
    have hn' : n ∉ S := fun h => (lt_irrefl n) (hn n h)
    refine ⟨insert (n+i) T, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnew, card_insert_of_notMem hn']
      omega
    · exact fun ht => appendFlip hp hm hpi (hpar ht) (hf ht)
    intro k hk
    rcases mem_insert.mp hk with rfl | hk'
    · exact ⟨n, mem_insert_self _ _, i, hi, hir, rfl⟩
    obtain ⟨m, hm', j, hj, hjr, heq⟩ := hw k hk'
    exact ⟨m, mem_insert_of_mem hm', j, hj, hjr, heq⟩

/-- From e+2 windows of length at least two, select r distinct indices
whose parities alternate in increasing order. -/
theorem pick_alternating (S : Finset ℕ) {r e : ℕ} (he : e+2 < r) (hs : S.card = e+2) :
    ∃ T : Finset ℕ, T.card = r ∧
      (∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, a < c → c < b → False) → a%2 ≠ b%2) ∧
      ∀ k ∈ T, ∃ n ∈ S, ∃ i : ℕ, e < i ∧ i < r ∧ k = n+i := by
  obtain ⟨T, hc, hf, hw⟩ :=
    gatherWindows S (r := r) (e := e) (by omega) (card_pos.mp (by omega))
  exact ⟨T, by omega, hf he, hw⟩

/-- Without a parity requirement, even singleton windows suffice. -/
theorem pick_loose (S : Finset ℕ) {r e : ℕ} (he : e+1 < r) (hs : S.card = e+2) :
    ∃ T : Finset ℕ, T.card = r ∧
      ∀ k ∈ T, ∃ n ∈ S, ∃ i : ℕ, e < i ∧ i < r ∧ k = n+i := by
  obtain ⟨T, hc, _, hw⟩ := gatherWindows S he (card_pos.mp (by omega))
  exact ⟨T, by omega, hw⟩

end OrderWindow
