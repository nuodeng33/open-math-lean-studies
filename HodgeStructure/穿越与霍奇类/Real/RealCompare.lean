import RealFamilies
import RealParity

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

/-- In the real family, two permanently complementary profiles can
occur precisely in the nontrivial one-zero regime. -/
def signedPass (r N e j : ℕ) :=
  r ≤ e+1 ∨ (r = e+2 ∧ 2 ≤ j) ∨ N ≤ j*(e+1)

theorem signed_cover (hr : 2 ≤ r) (hm : r ≤ m) (b N e j : ℕ) (hj : 0 < j) :
    Covers (slack (@signedSpectrum r) m e b N) j ↔ signedPass r N e j := by
  unfold signedPass
  rcases le_or_gt r (e+1) with hl|hl
  · exact iff_of_true (no_charge _ hr hm hl b N j hj) (Or.inl hl)
  rw [or_iff_right hl.not_ge]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with he|he
  · obtain ⟨F,hF,x,y,h⟩ := two_parities hr
    let a : Signed r := ⟨⟨F.a,F.nz,F.inj⟩,hF⟩
    have hp : Covers (slack (@signedSpectrum r) m e b N) j ↔ N ≤ r-1 ∨ 2 ≤ j := by
      rw [show e = r-2 by omega]
      exact parity_cover (@signedSpectrum r) hr hm a x y h b N j hj
    rw [hp]
    by_cases hj₂ : 2 ≤ j
    · exact iff_of_true (Or.inr hj₂) (Or.inl ⟨he.symm,hj₂⟩)
    rw [show j = 1 by omega,one_mul]
    omega
  rw [real_cover (@signedSpectrum r) hr hm (fun a => a.property) hl (fun _ => Or.inl he) b N j hj]
  omega

theorem signed_score (hr : 2 ≤ r) (hm : r ≤ m)
    (b N e j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    BatchScore (response (@signedSpectrum r) (m := m) e b N (by omega)) j
      (if signedPass r N e j then 0 else 1) :=
  family_score _ (fun i => (spectrum_cont r i).comp continuous_subtypeVal)
    hr hm b N e j hN hj (signed_cover hr hm b N e j hj)

/-- Same r = m = 42, N = 84, slack 39. Fixing only the domain of
frequencies changes the exact optimal error with two available profiles. -/
theorem comparison (b : ℕ) :
    BatchScore (response (@signedSpectrum 42) (m := 42) 39 b 84 (by decide)) 2 1 ∧
    BatchScore (response (@spectrum 42) (m := 42) 39 b 84 (by decide)) 2 0 := by
  constructor
  · simpa [signedPass] using
      signed_score (r := 42) (m := 42) (by decide) (by decide) b 84 39 2 (by decide) (by decide)
  simpa using
    universal (r := 42) (m := 42) (by decide) (by decide) b 84 39 2 (by decide) (by decide)

end Renewal
end SpectralMenu
end
