import CycleUpper
import Mathlib.RingTheory.RootsOfUnity.Complex

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}


abbrev All (r : ℕ) := {a : Fin r → ℂ // (∀ i, a i ≠ 0) ∧ Function.Injective a}

def spectrum (v : All r) : Modes r := ⟨v.val,v.property.1,v.property.2⟩

theorem spectrum_cont (r : ℕ) (i : Fin r) :
    Continuous (fun a : All r => (spectrum a).a i) :=
  (continuous_apply i).comp continuous_subtypeVal

/-- Every integer period at least r occurs even at fixed block count. -/
theorem circle (hr : 2 ≤ r) (hd : r ≤ d) :
    ∃ a : All r, ∀ k, Returns (spectrum a) k ↔ d ∣ k := by
  let z := Complex.exp (2*Real.pi*Complex.I/d)
  have hd' : d ≠ 0 := by omega
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ hd'
  let a : All r := ⟨fun i => z^i.val,fun i => pow_ne_zero _ (hz.ne_zero hd'),
    fun i j he => Fin.ext (hz.pow_inj (i.isLt.trans_le hd) (j.isLt.trans_le hd) he)⟩
  refine ⟨a,?_⟩
  intro k
  rw [← hz.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have he := h ⟨1,by omega⟩ ⟨0,by omega⟩
    change (z^1)^k=(z^0)^k at he
    simpa using he
  intro he i j
  change (z^i.val)^k=(z^j.val)^k
  rw [← pow_mul,← pow_mul,Nat.mul_comm _ k,Nat.mul_comm j.val k,pow_mul,pow_mul,he,one_pow,one_pow]

instance inhabited_spectra (r : ℕ) : Nonempty (All r) := by
  refine ⟨⟨freq,?_,?_⟩⟩
  · exact fun i => pow_ne_zero _ (by norm_num)
  intro i j h
  apply Fin.ext
  apply Nat.pow_right_injective (a := 2) (le_refl 2)
  change (2 : ℂ)^i.val = (2 : ℂ)^j.val at h
  exact_mod_cast h

theorem all_scores (hr : 2 ≤ r) (hm : r ≤ m) (b N e j : ℕ)
    (hN : 0 < N) (hj : 0 < j) :
    Intrinsic (slack (@spectrum r) m e b N) j (if min N r ≤ j*(e+1) then 0 else 1) := by
  obtain ⟨a,ha⟩ := circle hr le_rfl
  exact continuous_score spectrum (spectrum_cont r) hr hm b N e j hN hj
    (periodic_cover spectrum hr hm a ((ha r).mpr dvd_rfl) b N j e hj)

theorem exact_test {A : Type} [Nonempty A] [TopologicalSpace A] (F : A → Modes r)
    (cont : ∀ i, Continuous (fun a => (F a).a i)) (hr : 2 ≤ r) (hm : r ≤ m)
    (b N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    Intrinsic (optimal F m b N) j (if coversAll F N j then 0 else 1) := by
  have he : optimal F m b N = slack F m 0 b N := by
    funext x i
    simp [slack,optimal]
  have h := family_cover F hr hm b N j hj
  rw [he] at h ⊢
  exact continuous_score F cont hr hm b N 0 j hN hj h

end Renewal
end SpectralMenu
end
