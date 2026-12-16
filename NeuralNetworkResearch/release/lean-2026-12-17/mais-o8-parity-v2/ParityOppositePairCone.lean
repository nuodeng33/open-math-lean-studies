import ParityOppositePairExact

/-! A negative normalized pair imbalance is not a stable mode in the
strict double-subcritical regime. The constants here do not assume
constant masks; the actual logistic bridge is in the caller. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter
open scoped Topology

def pairImbalance (P : ℕ → ℝ) (n : ℕ) : ℝ := P n-P (n+1)

theorem fail_negative_pair {P X : ℕ → ℝ} {good : ℕ → Prop} {κ m C v : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1) (hm : 0 < m) (hC : 0 < C) (hv : 0 < v)
    (hP : ∀ n, 0 < P n) (hX : Tendsto X atTop (𝓝 0))
    (hLate : ∀ e > (0:ℝ), ∀ᶠ n in atTop, good n →
      good (n+2) ∧ P (n+2) ≤ C*P n ∧
      (pairImbalance P n ≤ 0 → X n < 0) ∧
      ∃ c ≥ -2*κ,
        P (n+2) ≤ (1-m)*P n+κ*pairImbalance P n+e*P n ∧
        pairImbalance P (n+2) ≤ (1+κ^2+c)*pairImbalance P n-κ*m*P n+e*P n ∧
        X (n+2)-X n ≤ v*pairImbalance P n+e*P n) :
    ∀ᶠ n in atTop, good n → 0 < pairImbalance P n := by
  let d := pairImbalance P
  let δ := min 1 (min (m/8) (κ*m/(4*C)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδm : δ ≤ m/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ*C ≤ κ*m/4 := by
    have hh : δ ≤ κ*m/(4*C) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hh
    nlinarith only [hh']
  let e := min (κ*m/16) (v*δ/2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e ≤ κ*m/16 := min_le_left _ _
  have he2 : e ≤ v*δ/2 := min_le_right _ _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hLate e he)
  have coeff {c : ℝ} (hc : -2*κ ≤ c) : 0 < 1+κ^2+c := by
    have hh := sq_pos_of_ne_zero (sub_pos.mpr hκ').ne'
    nlinarith only [hc,hh]
  have enter (n : ℕ) (hn : N≤n) (hg : good n) (hd : d n ≤ 0) :
      good (n+2) ∧ d (n+2) ≤ -δ*P (n+2) := by
    obtain ⟨hgn,hPC,_,c,hc,hA,hD,hG⟩ := hN n hn hg
    have h1 := mul_nonpos_of_nonneg_of_nonpos (coeff hc).le hd
    have h2 := mul_le_mul_of_nonneg_left hPC hδ.le
    have h3 := mul_le_mul_of_nonneg_right hδC (hP n).le
    have h4 := mul_le_mul_of_nonneg_right he1 (hP n).le
    exact ⟨hgn,by nlinarith only [hD,h1,h2,h3,h4,mul_pos (mul_pos hκ hm) (hP n)]⟩
  have stay (n : ℕ) (hn : N≤n) (hg : good n) (hd : d n ≤ -δ*P n) :
      good (n+2) ∧ d (n+2) ≤ -δ*P (n+2) ∧ X (n+2) ≤ X n := by
    obtain ⟨hgn,hPC,_,c,hc,hA,hD,hG⟩ := hN n hn hg
    have hA' := mul_le_mul_of_nonneg_left hA hδ.le
    have hCoeff : 0 ≤ 1+κ^2+c+δ*κ := by
      linarith only [coeff hc,mul_nonneg hδ.le hκ.le]
    have hD' := mul_le_mul_of_nonneg_left hd hCoeff
    have h1 : c*δ ≥ -2*κ*δ := mul_le_mul_of_nonneg_right hc hδ.le
    have h2 : 2*κ*δ ≤ κ*m/4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hδm hκ.le]
    have h3 : (1+δ)*e ≤ κ*m/8 := by
      nlinarith only [he1,mul_le_mul_of_nonneg_right hδ1 he.le]
    have hsum :
        (1+κ^2+c+δ*κ)*(-δ)+(δ*(1-m)-κ*m)+(1+δ)*e ≤ 0 := by
      nlinarith only [h1,h2,h3,mul_nonneg (sq_nonneg κ) hδ.le,
        mul_nonneg (sq_nonneg δ) hκ.le,mul_nonneg hδ.le hm.le,mul_nonneg hκ.le hm.le]
    have hsum' := mul_nonpos_of_nonpos_of_nonneg hsum (hP n).le
    have hY := mul_le_mul_of_nonneg_left hd hv.le
    have hY' := mul_le_mul_of_nonneg_right he2 (hP n).le
    refine ⟨hgn,?_,?_⟩
    · nlinarith only [hA',hD,hD',hsum']
    · nlinarith only [hG,hY,hY',mul_nonneg (mul_nonneg hv.le hδ.le) (hP n).le]
  refine eventually_atTop.mpr ⟨N,fun n hn hg => ?_⟩
  by_contra! hd
  obtain ⟨hgn,hDn⟩ := enter n hn hg hd
  have hXn : X (n+2)<0 := (hN (n+2) (by omega) hgn).2.2.1
    (hDn.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (hP _).le))
  have hloop (j : ℕ) :
      good (n+2+2*j) ∧ d (n+2+2*j) ≤ -δ*P (n+2+2*j) ∧ X (n+2+2*j) ≤ X (n+2) := by
    induction j with
    | zero => simpa using And.intro hgn (And.intro hDn (le_refl (X (n+2))))
    | succ j ih =>
      have hh := stay (n+2+2*j) (by omega) ih.1 ih.2.1
      rw [show n+2+2*(j+1)=n+2+2*j+2 by omega]
      exact ⟨hh.1,hh.2.1,hh.2.2.trans ih.2.2⟩
  have hlim : Tendsto (fun j : ℕ => X (n+2+2*j)) atTop (𝓝 0) := by
    apply hX.comp
    simpa only [Nat.add_comm (n+2)] using parity_time (n+2)
  have hh := hlim.eventually (lt_mem_nhds hXn)
  obtain ⟨j,hj⟩ := hh.exists
  exact hj.not_ge (hloop j).2.2

#print axioms fail_negative_pair
end MAIS.CoinLine.Parity.SingleTail
