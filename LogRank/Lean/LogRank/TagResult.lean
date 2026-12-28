module

public import LogRank.TagEquivalence

/-! The exact empty-list transition and necessary high orders persist for least-norm inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable {T : Finset ℕ}

/-- A degree-k minimum fit and a degree-2k test live in different spaces.
Restricting to the former does not permit skipping any doubling interval. -/
theorem CoversMin.band (h : CoversMin T k d C) (hd : 2*k ≤ d) (hs : 1 ≤ s)
    (hk : 6*s ≤ k) : Hits T s :=
  CoversFits.band (h.fits (by omega) hd) hd hs hk

theorem CoversMin.card (h : CoversMin T k d C) (hd : 2*k ≤ d) (hk : 6*2^j ≤ k) :
    j+1 ≤ T.card :=
  hits_many fun _ hi => h.band hd (Nat.two_pow_pos _)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)).trans hk)

theorem CoversMin.two_mem (h : CoversMin T k d C) (hd : 2*k ≤ d) (hk : 6 ≤ k) :
    2 ∈ T := CoversFits.two_mem (h.fits (by omega) hd) hk hd

theorem min_empty_iff (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    (∃ C : ℝ, CoversMin ∅ k d C) ↔ k ≤ 5 :=
  (exists_congr fun _ => minimum_iff hk hd).trans (covers_empty_iff hk hd)

theorem min_range (hk : 1 ≤ k) (hd : 2*k ≤ d) :
    CoversMin (Icc 1 (2*k)) k d (fee k d) := CoversFits.minimal (covers_range hk hd) hd

end LogRank.NilTest
