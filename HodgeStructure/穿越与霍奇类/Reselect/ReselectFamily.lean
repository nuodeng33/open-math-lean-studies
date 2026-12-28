import ReselectGap
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Prod

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

/-- A candidate is represented by its integer coefficient costs.
Only the prefix up to the given order is used. -/
def bill (f : ℕ → ℕ) (n : ℕ) := (range (n+1)).sup f

def rate (f : ℕ → ℕ) (n : ℕ) :=
  (range (n+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ fun i => (f i:ℝ)/i

def cheapest (A : ℕ → Set (ℕ → ℕ)) (n : ℕ) :=
  sInf ((fun f => bill f n) '' A n)

def best (A : ℕ → Set (ℕ → ℕ)) (n : ℕ) :=
  sInf ((fun f => rate f n) '' A n)

/-- The two substantive inputs are late attainment of the largest
ratio and its eventual strict improvement on every prolonged prefix. -/
structure Family (A : ℕ → Set (ℕ → ℕ)) (Q L D : ℕ) : Prop where
  positive : 0 < L
  live : ∀ n ≥ Q, (A n).Nonempty
  cut : ∀ n ≥ Q, ∀ m ≥ n, ∀ f ∈ A m, ∃ g ∈ A n, ∀ j ≤ n, g j = f j
  cap : ∀ n ≥ Q, ∀ f ∈ A n, ∀ j ≤ n, f j ≤ D*j
  late : ∀ n ≥ Q, ∀ f ∈ A n, ∃ j, 0 < j ∧ j ≤ n ∧ n < j+L ∧ rate f n * j = f j
  improve : ∀ n ≥ Q, ∃ m ≥ n, ∀ f ∈ A m, rate f n < rate f m

variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}

theorem rate_le (n : ℕ) (f : ℕ → ℕ) {v : ℝ} (h : ∀ i ≤ n, (f i:ℝ)/i ≤ v) :
    rate f n ≤ v := (sup'_le_iff _ _).mpr
      fun _ hi => h _ (Nat.le_of_lt_succ (mem_range.mp hi))

theorem le_rate (f : ℕ → ℕ) {i : ℕ} (h : i ≤ n) :
    (f i:ℝ)/i ≤ rate f n :=
  le_sup' (s := range (n+1)) (fun j => (f j:ℝ)/j) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem rate_nn (f : ℕ → ℕ) (n : ℕ) : 0 ≤ rate f n := by
  simpa using le_rate f (Nat.zero_le n)

theorem bill_le (f : ℕ → ℕ) (n : ℕ) (hz : f 0 = 0) :
    (bill f n:ℝ) ≤ rate f n * n := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup'
    (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) f
  rw [Finset.sup'_eq_sup] at he
  have hb := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show bill f n = f i from he]
  rcases i.eq_zero_or_pos with h|h
  · rw [h,hz,Nat.cast_zero]; exact mul_nonneg (rate_nn _ _) (Nat.cast_nonneg _)
  exact ((div_le_iff₀ (Nat.cast_pos.mpr h)).mp (le_rate f hb)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (rate_nn f n))

theorem Family.paid (h : Family A Q L D) (hn : Q ≤ n) :
    ∃ f ∈ A n, cheapest A n = bill f n :=
  (Nat.sInf_mem ((h.live n hn).image (fun f => bill f n))) |>.imp
    fun _ h => ⟨h.1,h.2.symm⟩

theorem Family.winner (h : Family A Q L D) (hn : Q ≤ n) :
    ∃ f ∈ A n, best A n = rate f n := by
  let S := (fun f => rate f n) '' A n
  let t := ((range (n+1)) ×ˢ (range (D*n+1))).image (fun p => (p.2:ℝ)/p.1)
  have hmem (f) (hf : f ∈ A n) : rate f n ∈ t := by
    obtain ⟨j,hj,he,_h,hr⟩ := h.late _ hn f hf
    have hp := (h.cap _ hn _ hf j he).trans (Nat.mul_le_mul_left D he)
    refine mem_image.mpr ⟨(j,f j),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he),
        mem_range.mpr (Nat.lt_succ_of_le hp)⟩,?_⟩
    exact (div_eq_iff (Nat.cast_pos.mpr hj).ne').mpr hr.symm
  obtain ⟨f,hf⟩ := h.live n hn
  obtain ⟨v,hv,hm⟩ := (t.filter (· ∈ S)).exists_min_image id
    ⟨rate f n,mem_filter.mpr ⟨hmem f hf,⟨f,hf,rfl⟩⟩⟩
  have hl : IsLeast S v := ⟨(mem_filter.mp hv).2, by
    rintro _ ⟨g,hg,rfl⟩
    exact hm _ (mem_filter.mpr ⟨hmem g hg,⟨g,hg,rfl⟩⟩)⟩
  obtain ⟨g,hg,he⟩ := hl.1
  exact ⟨g,hg,hl.csInf_eq.trans he.symm⟩

end Reselection
end
