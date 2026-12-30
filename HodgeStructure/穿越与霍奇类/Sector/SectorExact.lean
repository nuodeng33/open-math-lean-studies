import SectorTariff
import Mathlib.Tactic.NormNum

open Finset
namespace Sector

variable {n : ℕ} {U : Type} {S : U → Set (Fin n)} {phase fee : U → ℕ}

def bill (n : ℕ) := if n = 8 then 153 else 209

theorem all_sum (hn : n=8 ∨ n=9) : (∑ a : Fin n, price a) = bill n := by
  rcases hn with rfl|rfl <;> norm_num [Fin.sum_univ_succ, price, p, bill]

theorem cap (hn : n=8 ∨ n=9) (M : ℕ) :
    (∀ a ∈ (univ : Finset (Fin n)), price a ≤ M) ↔ 2*p n ≤ M := by
  constructor
  · intro h
    let a : Fin n := ⟨0,by omega⟩
    have t : price a = 2*p n := ite_eq_left (show 0 + 7 < n by omega)
    exact t ▸ h a (mem_univ _)
  · intro h a _
    unfold price
    split <;> omega

theorem resources [Nonempty U] (hn : n=8 ∨ n=9) (h : compatible S phase)
    (lo : ∀ u, ∀ a ∈ S u, price a ≤ fee u)
    (hi : ∀ a, ∃ u, a ∈ S u ∧ fee u = price a)
    (j B M : ℕ) :
    feasible S fee univ j B M ↔ n ≤ j ∧ bill n ≤ B ∧ 2*p n ≤ M := by
  rw [agenda hn h lo hi,card_univ,Fintype.card_fin,all_sum hn,cap hn]

end Sector
