module

public import LogRank.PurlRoot

/-! Explicit feasibility for the variable-precision plan. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

theorem feasible {z₀ n p s B : ℕ} (hz : 8 ≤ z₀) (hn : n = z₀^2)
    (hp : 2^(4096*n) ≤ p) (hs : 2^(2^40*n^2) ≤ s) (h : Refine.Parameters p s B) :
    ∃ k c, Plan z₀ n p s B k c := by
  have hn' : 8 ≤ n := (hz.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) z₀)).trans_eq hn.symm
  obtain ⟨c,hroot,hhigh,hbound,hsize⟩ := purl_root hn' hs
  refine ⟨size n*p,c,h,hz,hn,hp,hs,rfl,?_,hroot,hhigh,hbound,?_,?_⟩
  · have hp' : p ≤ s := (Nat.le_mul_of_pos_left _ (by decide)).trans h.scale
    rw [Nat.cast_mul,← mul_assoc,pow_succ',hroot]
    exact mul_le_mul hsize (Nat.cast_le.mpr hp') (by positivity)
      ((by positivity : (0:ℝ) ≤ 2^6400).trans hhigh)
  · rw [h.power,pow_mul]
    exact Nat.pow_le_pow_left (purl_width hn' hs) _
  · rw [h.power,← Nat.mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left (purl_price hs) _

end LogRank.Oriole
