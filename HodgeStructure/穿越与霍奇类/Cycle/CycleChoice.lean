import CyclePattern
import CycleBasis

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

theorem least (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) {x : Profile r} {c : ℕ}
    (h : Pay F m x n c) : n+1 ≤ c := by
  obtain ⟨k,hk,hs⟩ := live F hr x n
  by_contra! hc
  exact hs (necessary F (by omega) h (by omega) (by omega))

theorem best_iff (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (x : Profile r) (n : ℕ) :
    Best F m x n ↔ Wins F x n := by
  rw [← clears_iff F hr hm]
  constructor
  · obtain ⟨y,hy,_⟩ := exists_winner F hr n
    exact fun h => h y (n+1) ((clears_iff F hr hm y n).mpr hy)
  exact fun h _ _ hy => more F (by omega) h (least F hr hm hy)

theorem unique_price (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (n : ℕ) :
    (∃! x : Profile r, Pay F m x n (n+1)) ∧
    ∀ (x : Profile r) c, Pay F m x n c → n+1 ≤ c := by
  simp only [clears_iff F hr hm]
  exact ⟨exists_winner F hr n,fun _ _ h => least F hr hm h⟩

theorem price_again (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (x : Profile r)
    (h : Best F m x n) (d : ℕ) : Best F m x (n+d) ↔ Returns F d := by
  rw [best_iff F hr hm] at h ⊢
  exact wins_again F hr x h d

def achieves (F : Modes r) (m b N : ℕ) (x : Profile r) (i : Fin N) : Prop :=
  Best F m x (b+i.val)

def enough (F : Modes r) (N j : ℕ) : Prop :=
  N ≤ j ∨ ∃ d, 0 < d ∧ d ≤ j ∧ Returns F d

theorem classify (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m)
    (b N j : ℕ) (hj : 0 < j) :
    Covers (achieves F m b N) j ↔ enough F N j := by
  have hh (n : ℕ) : ∃ x, ∀ y, Wins F y n ↔ y = x := by
    obtain ⟨x,hx,hu⟩ := exists_winner F hr n
    exact ⟨x,fun y => ⟨hu y,fun he => he.symm ▸ hx⟩⟩
  choose a ha using hh
  have he : achieves F m b N = fun x i => x = a (b+i.val) := by
    funext x i
    exact propext ((best_iff F hr hm x _).trans (ha _ _))
  have hret (n d : ℕ) : a (n+d) = a n ↔ Returns F d := by
    rw [eq_comm,← ha]
    exact wins_again F hr _ ((ha n _).mpr rfl) d
  rw [he]
  exact orders a _ hret b N j hj

end Renewal
end SpectralMenu
end
