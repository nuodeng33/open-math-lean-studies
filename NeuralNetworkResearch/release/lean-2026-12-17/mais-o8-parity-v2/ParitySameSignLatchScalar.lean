import ParitySingleSame
import ParitySingleChord

/-! Same-sign, near-neutral one-tie tail: scalar positive-start latch. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter Set
open scoped Topology

/-- One off-to-on crossing forces a separated pair ratio. -/
theorem entry_ratio {z w z' p n c₀ c₁ A : ℝ}
    (hz : z ≤ 0) (hz' : 0 < z') (hp : 0 < p) (hc : 0 < c₁)
    (h₀ : w-z = p*c₀) (h₁ : z'-w = -n*c₁) (hA : c₀ ≤ A*c₁) :
    n / p < A := by
  apply (div_lt_iff₀ hp).2
  apply (mul_lt_mul_right hc).mp
  linarith only [hz,hz',h₀,h₁,mul_le_mul_of_nonneg_left hA hp.le]

/-- Entry preserves a margin in the next pair, without requiring
    contraction of all consecutive amplitudes. -/
theorem after_entry {r r' v k b₁ A B e : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hk : 0 ≤ k)
    (hA : r ≤ A) (hB : B ≤ 1) (hAB : 8*e ≤ B-A)
    (he : 0 ≤ e) (hV : 1-5*e ≤ v) (hb : b₁ ≤ 1+2*e)
    (hstep : r'*v = b₁*r-k*v) : r' ≤ B := by
  have ha : 0 ≤ A := hr.le.trans hA
  have hb0 : 0 ≤ B := ha.trans (by linarith only [hAB,he])
  have hA1 : A ≤ 1 := (show A≤B by linarith only [hAB,he]).trans hB
  apply (mul_le_mul_right hv).mp
  linarith only [hstep,
    mul_nonneg hk hv.le,
    mul_le_mul_of_nonneg_right hb hr.le,
    mul_le_mul_of_nonneg_left hA (show 0 ≤ 1+2*e by linarith only [he]),
    mul_le_mul_of_nonneg_left hV hb0,
    mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 2*e by positivity),
    mul_le_mul_of_nonneg_left hB (show 0 ≤ 5*e by positivity), hAB,he]

/-- A same-mask pair's error cancels between the two exact ratio
    recurrences. The remaining curvature term drives the ratio down. -/
theorem smooth_pair_ratio {r r' v k₁ k₂ κ b₀ b₁ B e : ℝ}
    (hr : 0 < r) (hR : r ≤ B) (hB : B ≤ 1)
    (hv : 0 < v) (hV : v ≤ 2) (hκ : 0 < κ) (he : 0 ≤ e)
    (hgap : 4*e ≤ κ*(v-B^2))
    (hk₁ : k₁ ≤ κ+e) (hk₂ : κ-e ≤ k₂) (hh : b₁-b₀ ≤ e)
    (hStep₀ : v = b₀-k₁*r) (hStep₁ : r'*v = b₁*r-k₂*v) :
    r' ≤ r := by
  have hr1 : r ≤ 1 := hR.trans hB
  have hr2 : r^2 ≤ 1 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr1),hr1]
  have hR2 := pow_le_pow_left₀ hr.le hR 2
  apply (mul_le_mul_right hv).mp
  have hEq : r'*v-r*v = r*(b₁-b₀)+k₁*r^2-k₂*v := by
    linear_combination hStep₁-r*hStep₀
  linarith only [hEq,hgap,
     mul_le_mul_of_nonneg_left hh hr.le, mul_le_mul_of_nonneg_left hr1 he,
     mul_le_mul_of_nonneg_right hk₁ (sq_nonneg r),
     mul_le_mul_of_nonneg_left hR2 hκ.le,
     mul_le_mul_of_nonneg_left hr2 he,
     mul_le_mul_of_nonneg_right hk₂ hv.le, mul_le_mul_of_nonneg_left hV he]

/-- A permanent good positive-start cone is forced after a late off/on
    crossing. Either the positive starts are ultimately active (thus 11),
    or they are ultimately inactive (thus 00 or 01). -/
theorem eventual_phase_latch (on : ℕ → Prop) (good : ℕ → Prop)
    (hEnter : ∀ᶠ n in atTop, ¬ on n → on (n+1) → good (n+1))
    (hKeep : ∀ᶠ n in atTop, on n → good n → on (n+1) ∧ good (n+1)) :
    (∀ᶠ n in atTop, on n) ∨ (∀ᶠ n in atTop, ¬ on n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hEnter.and hKeep)
  by_cases h : ∃ n ≥ N, ¬ on n ∧ on (n+1)
  · obtain ⟨n,hn,h₀,h₁⟩ := h
    left
    refine eventually_atTop.mpr ⟨n+1,?_⟩
    have R : ∀ k ≥ n+1, on k ∧ good k := by
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => exact ⟨h₁,(hN n hn).1 h₀ h₁⟩
      | succ k hk ih => exact (hN k (by omega)).2 ih.1 ih.2
    exact fun k hk => (R k hk).1
  · by_cases h' : ∀ n ≥ N, on n
    · exact .inl (eventually_atTop.mpr ⟨N,h'⟩)
    · push Not at h'
      obtain ⟨n,hn,h₀⟩ := h'
      right
      refine eventually_atTop.mpr ⟨n,fun k hk => ?_⟩
      induction k,hk using Nat.le_induction with
      | base => exact h₀
      | succ k hk ih => exact fun hk' => h ⟨k,by omega,ih,hk'⟩

end MAIS.CoinLine.Parity.SingleTail

