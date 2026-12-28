import CycleAll

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

/-- Even the shortest common positive return needs at least r steps.
Obtain the bound from the local window theorem, with slack zero. -/
theorem returns_size (F : Modes r) (hr : 2 ≤ r) (hd : 0 < d)
    (h : Returns F d) : r ≤ d := by
  let G := fun _ : Unit => F
  have he : optimal G r 0 r = slack G r 0 0 r := by
    funext x i
    simp [slack, optimal]
  have hc := (family_cover G hr le_rfl 0 r d hd).mpr
    (Or.inr ⟨(),d,hd,le_rfl,h⟩)
  rw [he] at hc
  simpa using short_lower G hr le_rfl hc

/-- A single geometric progression has no positive return. -/
def powers (r : ℕ) : Modes r where
  a := freq
  nz := fun i => pow_ne_zero _ (by norm_num)
  inj := by
    intro i j h
    apply Fin.ext
    apply Nat.pow_right_injective (a := 2) (le_refl 2)
    change (2 : ℂ)^i.val = (2 : ℂ)^j.val at h
    exact_mod_cast h

theorem never_returns (hr : 2 ≤ r) (hd : 0 < d) : ¬ Returns (powers r) d := by
  intro h
  have he := h ⟨1,by omega⟩ ⟨0,by omega⟩
  change ((2:ℂ)^1)^d=((2:ℂ)^0)^d at he
  rw [pow_one,pow_zero,one_pow] at he
  have hn : (2:ℕ)^d=2^0 := by exact_mod_cast (he.trans (pow_zero (2:ℂ)).symm)
  exact hd.ne' (Nat.pow_right_injective (a := 2) (le_refl 2) hn)

/-- The same price curve can have every finite return time d >= r.
The number of distinct optimal profiles on N consecutive budgets is
min N d, even when the starting budget is changed. -/
theorem every_period (hr : 2 ≤ r) (hm : r ≤ m) (hd : r ≤ d) :
    ∃ F : Modes r,
      (∀ n, ∃! x : Profile r, Pay F m x n (n+1)) ∧
      (∀ (x : Profile r) n c, Pay F m x n c → n+1 ≤ c) ∧
      (∀ n (x : Profile r), Best F m x n →
         ∀ k, Best F m x (n+k) ↔ d ∣ k) ∧
      ∀ b N j, 0 < j → (Covers (achieves F m b N) j ↔ min N d ≤ j) := by
  obtain ⟨a,ha⟩ := circle hr hd
  let F := spectrum a
  refine ⟨F,fun n => (unique_price F hr hm n).1,
    fun _ n => (unique_price F hr hm n).2 _,?_,?_⟩
  · exact fun n x h k => (price_again F hr hm x h k).trans (ha k)
  intro b N j hj
  rw [classify F hr hm b N j hj,min_le_iff]
  refine ⟨?_,?_⟩
  · rintro (h|⟨k,hk,hj',he⟩)
    · exact Or.inl h
    exact Or.inr ((Nat.le_of_dvd hk ((ha _).mp he)).trans hj')
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr ⟨d,by omega,h,(ha _).mpr dvd_rfl⟩

theorem no_period (hr : 2 ≤ r) (hm : r ≤ m) (b N j : ℕ) (hj : 0 < j) :
    Covers (achieves (powers r) m b N) j ↔ N ≤ j := by
  rw [classify _ hr hm b N j hj]
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨k,hk,_,he⟩)
  · exact h
  exact (never_returns hr hk he).elim

end Renewal
end SpectralMenu
end
