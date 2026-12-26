import RankCompetition.TR05.FourAll
import RankCompetition.TR05.TwinFinish

/-!
Disjoint coefficient planes for three modes. Allow a partially
occupied plane, a spare row, and truncation to arbitrary lower ranks.
For an even last size and a multiple of it as the rank cap, the only
size restrictions beyond the ambient count are the two side lengths.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence

theorem three_planes {n : Fin 3 → ℕ} (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    {t m k : ℕ} (hm : 0 < m) (hc : 2*m ≤ n 2) (ha : 2*t ≤ n 0) (hb : 2*t ≤ n 1)
    (ht : t ≤ k) (hk : k ≤ m*t) (hu : r ≤ 2*k)
    (h : 2*(k-t) + t*(n 0+n 1) ≤ n 0*n 1) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  refine from_mixed (by decide) hn hr hg (fun p => ?_)
  exact (Twin.fitted p hn hm hc ha hb ht hk h).down (by omega)

theorem three_even {n : Fin 3 → ℕ} (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    {t : ℕ} (hc : Even (n 2)) (ha : 2*t ≤ n 0) (hb : 2*t ≤ n 1)
    (hu : r ≤ n 2*t) (h : t*(n 0+n 1+n 2-2) ≤ n 0*n 1) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨m,hm⟩ := hc
  have he := hn 2
  have hp : 0 < m := by omega
  have ht : t ≤ m*t := by simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ m from hp)
  refine three_planes hn hr hg hp (by omega) ha hb ht le_rfl ?_ ?_
  · rw [hm,add_mul] at hu
    omega
  have hx : t*(n 0+n 1+n 2) = t*(n 0+n 1)+2*(m*t) := by rw [hm];ring
  rw [Nat.mul_sub,hx] at h
  omega

end RankCompetition.TR05
