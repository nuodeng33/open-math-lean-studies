import ParityUpward
import ParityNoTop
import ParityVisible
import ParitySegment
/-! # §2 two-tie isolation: dispose of nonadmissible orientations. -/
noncomputable section
namespace MAIS.CoinLine.ParityIsolation
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem probe_pos {U : Hidden} (hv : 0 < gate U (probe L)) : 0 < U.1 + U.2.1*414 := by
  rw [input.2.2.2.2] at hv
  simpa [gate] using hv

theorem active_top_expr {U : Hidden} {t : Site} (ht : c t = L) (ha : 0 < g U t) :
    0 < U.1+U.2.1*p t+U.2.2*L := by
  simpa only [g,gate,x,ht] using ha

theorem nonzero_price {U : Hidden} (hv : 0 < gate U (probe L)) {t : Site} (ht : c t = L)
    (ha : 0 < g U t) {i : Site} (hi : g U i = 0) : U.2.1 ≠ 0 := by
  intro hz
  have h0 := probe_pos hv
  have hL := active_top_expr ht ha
  rw [hz,zero_mul,add_zero] at h0 hL
  change U.1 + U.2.1*p i + U.2.2*c i = 0 at hi
  rw [hz,zero_mul,add_zero] at hi
  by_cases hsg : 0 ≤ U.2.2
  · linarith only [h0,hi,mul_nonneg hsg (Nat.cast_nonneg (c i))]
  · have hle : (c i : ℝ) ≤ L := Nat.cast_le.mpr (encoded i).2.2.1
    linarith only [hL,hi,mul_le_mul_of_nonpos_left hle (le_of_not_ge hsg)]

theorem oriented {U : Hidden} (hb : balanced U) (hv : 0 < gate U (probe L)) {t : Site}
    (ht : c t = L) (ha : 0 < g U t) {i : Site} (hi : g U i = 0) :
    (0 < U.2.1 ∧ U.2.2 < 0) ∨ (U.2.1 < 0 ∧ U.2.2 < U.2.1) := by
  rcases lt_or_gt_of_ne (nonzero_price hv ht ha hi) with hn|hp
  · refine Or.inr ⟨hn,lt_of_not_ge fun hle => ?_⟩
    apply mirror_balance_obstruction hle _ hb
    by_cases hsg : 0 ≤ U.2.2
    · linarith only [probe_pos hv,mul_nonpos_of_nonpos_of_nonneg hn.le (by norm_num : (0:ℝ)≤414),hsg]
    · have hL := active_top_expr ht ha
      have hp : 0 ≤ (p t : ℝ) := Nat.cast_nonneg _
      have hl : (1:ℝ) ≤ L := by norm_num [L]
      linarith only [hL,mul_nonpos_of_nonpos_of_nonneg hn.le hp,
        mul_le_mul_of_nonpos_left hl (le_of_not_ge hsg)]
  · exact Or.inl ⟨hp,lt_of_not_ge fun hle => no_upward_balance hp hle hv.le hb⟩

theorem different_coin {U : Hidden} (hu : U.2.1 ≠ 0) {i j : Site}
    (hne : i ≠ j) (hi : g U i = 0) (hj : g U j = 0) : c i ≠ c j := by
  intro hc
  change U.1+U.2.1*p i+U.2.2*c i = 0 at hi
  change U.1+U.2.1*p j+U.2.2*c j = 0 at hj
  rw [hc] at hi
  have hmul : U.2.1*((p i:ℝ)-(p j:ℝ)) = 0 := by linarith only [hi,hj]
  have hp : p i = p j := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu)
  obtain ⟨k,_,hk⟩ := encoding_bijective (p j) (c j)
    (encoded j).1 (encoded j).2.1 (encoded j).2.2.1 (encoded j).2.2.2.1
  exact hne ((hk i ⟨hp,hc⟩).trans ((hk j ⟨rfl,rfl⟩).symm))

#print axioms oriented
#print axioms different_coin


end MAIS.CoinLine.ParityIsolation
