import LumenCenter
import LumenFlag

namespace KSLumen
open Module

theorem small_table {a : ℕ} (ha : 90 ≤ a) :
    a + 4 - (a-2)/2 - (a-12)/2 - 1 ≤ 11 := by
  have ⟨h,_,_⟩ := line_count ha
  omega

theorem spectral {B E V : Type} [AddCommGroup B] [Module ℚ B] [DecidableEq B]
    [Fintype E] [Fintype V] (card : Fintype.card E = 45)
    {b : E × Bool → B} (h : FreeSum b)
    (a g : ℕ) (C : Submodule ℚ B) [Module.Finite ℚ C]
    (flags : 90 ≤ a → finrank ℚ C ≤ a + 4 - (a-2)/2 - (a-12)/2 - 1)
    (cases :
      (∃ r u m k : ℕ, 90 ≤ m ∧ m < 6*k ∧ 2*k ≤ m ∧
        m.choose k ≤ u ∧ 28 ≤ r ∧ (r-14)*(r-13) ≤ 2*u ∧ u ≤ 24*m*r)
      ∨ (∃ r u l : ℕ, 89 ≤ l ∧ 2^(l-1) ≤ u ∧ 28 ≤ r ∧
        (r-14)*(r-13) ≤ 2*u ∧ u ≤ 16*l*r)
      ∨ ∃ (cent : V → B) (ends : E × Bool → V) (S : V → Finset B)
          (rank euler : V → ℕ),
        (∀ i, b (i,false) + b (i,true) = cent (ends (i,false)) + cent (ends (i,true))) ∧
        (∀ v p, b p ∈ S v) ∧
        (∀ v, ∃ i : E, ∀ p, b (i,false) + b (i,true) - b p ∈ S v) ∧
        (∀ v, 2 ≤ rank v) ∧ (∀ v, (S v).card ≤ euler v) ∧
        (∑ v, rank v ≤ a) ∧ (∑ v, euler v ≤ 2*g + 88) ∧
        (90 ≤ a → ∀ v, cent v ∈ C)) : False := by
  rcases cases with hw | hs | he
  · obtain ⟨_,_,_,_,hm,hk,hk',hi,hr,hg,ha⟩ := hw
    exact no_wedge hm hk hk' hi hr hg ha
  · obtain ⟨_,_,_,hl,hi,hr,hg,ha⟩ := hs
    exact no_spin hl hi hr hg ha
  · obtain ⟨cent,ends,S,rank,euler,pair,hS,hS',hr,hg,hd,hv,hc⟩ := he
    have h90 := (budget h card cent ends pair S hS hS' rank euler hr hg a g hd hv).2.1
    exact no_centers h card cent ends pair C (hc h90) ((flags h90).trans (small_table h90))

end KSLumen