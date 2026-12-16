import ParityChartPrimeResidues

/-! Original Appendix B.1–B.2 integer normalization. No mask is assumed
fixed and no chart coefficient is rounded. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem tied_e_factor (j : ℕ) :
    primeDot (1,255+5*(j:PR),12*(j:PR)) ePrime=106*((12*(j:PR))-827) := by
  unfold primeDot ePrime
  let z : PR := j
  change 1 * (13489:PR) + (255+5*z)*2530615+(12*z)*(-2181792)=106*(12*z-827)
  have h₁ : ((13489+255*2530615:ℤ):PR)=((-106*827:ℤ):PR) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 1361).mpr (by decide +kernel)
  have h₂ : ((5*2530615+12*(-2181792):ℤ):PR)=((106*12:ℤ):PR) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 1361).mpr (by decide +kernel)
  push_cast at h₁ h₂
  linear_combination h₁+z*h₂

theorem tied_prime_values {i : Site} (hi : H i=0) :
    primeDot (sitePrime i) gPrime ≠ 0 ∧ primeDot (sitePrime i) ePrime ≠ 0 := by
  obtain ⟨hc,hp,hj,_⟩ := tie_index hi
  let j := c i/12-1+1
  have hj₀ : 1 ≤ j := by unfold j; omega
  have hj₁ : j ≤ 68 := by unfold j; omega
  change c i=12*j at hc
  change p i=255+5*j at hp
  have ht : (p i : PR)=255+5*(j:PR) := by simp only [hp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have ht' : (c i : PR)=12*(j:PR) := by simp only [hc,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨_,_,hT⟩ := Length827Grid.contact
  obtain ⟨hN,hGap⟩ := hT j hj₀ hj₁
  have hN' : ((1+713*(255+5*j)+827*(12*j) : ℕ):PR) ≠ 0 := by
    intro h
    exact hN (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hGap' : ((827-12*j:ℕ):PR) ≠ 0 := by
    intro h
    exact hGap (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  rw [sitePrime,ht,ht']
  constructor
  · have he : primeDot (1,255+5*(j:PR),12*(j:PR)) gPrime =
        (895:PR)*((1+713*(255+5*j)+827*(12*j):ℕ):PR) := by
      push_cast
      simp only [primeDot,gPrime,TPrime,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [he];exact mul_ne_zero (by decide +kernel) hN'
  · have he : (12*(j:PR))-827 = -((827-12*j:ℕ):PR) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [tied_e_factor,he]
    exact mul_ne_zero (by decide +kernel) (neg_ne_zero.mpr hGap')


#print axioms tied_prime_values


end MAIS.CoinLine.ParityChart
