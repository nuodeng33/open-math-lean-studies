import ParityHistStrip
/-! Sum the last-close-index layers, starting at any requested cutoff. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {γ F H : ℝ}

theorem geometric_from (h0 : 0 ≤ γ) (h1 : γ < 1) (n J : ℕ) :
    (∑ j : Fin n, if J ≤ j.val then γ^j.val else 0) ≤ γ^J / (1-γ) := by
  have h : (∑ j : Fin n, if J ≤ j.val then γ^j.val else 0) * (1-γ) +
      γ^(max J n) = γ^J := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      change ((∑ j : Fin n, if J ≤ j.val then γ^j.val else 0) +
        (if J ≤ n then γ^n else 0)) * (1-γ) + γ^(max J (n+1)) = _
      split
      next hh =>
        rw [max_eq_right hh] at ih
        rw [max_eq_right (hh.trans (Nat.le_succ _)),pow_succ]
        linarith only [ih]
      next hh =>
        have ht : n+1 ≤ J := Nat.lt_of_not_ge hh
        rw [max_eq_left (Nat.le_of_lt ht)] at ih
        rw [max_eq_left ht,add_zero]
        exact ih
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  exact le_of_le_of_eq (le_add_of_nonneg_right (pow_nonneg h0 _)) h

theorem charge_sum (h0 : 0 ≤ γ) (h1 : γ < 1) (F H r : ℝ)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hr : 0 ≤ r) (J : ℕ) (T : Set ℝ)
    (A : Finset (Fin n → ι)) (E : Fin n → (Fin n → ι) → Set Base)
    (hc : ∀ j : Fin n, J ≤ j.val → (∑ w ∈ A, volume (E j w)) ≤
      ENNReal.ofReal (F*H*r*γ^j.val) * volume T) :
    ∑ w ∈ A, volume (⋃ j : Fin n, ⋃ (_h : J ≤ j.val), E j w) ≤
      ENNReal.ofReal ((F*H/(1-γ))*r*γ^J) * volume T := by
  let I := Finset.univ.filter (fun j : Fin n => J ≤ j.val)
  have he (w : Fin n → ι) : (⋃ j : Fin n, ⋃ (_h : J ≤ j.val), E j w) =
      ⋃ j ∈ I, E j w := by simp only [I,mem_filter,Finset.mem_univ,true_and]
  simp_rw [he]
  refine (Finset.sum_le_sum (fun w _ => measure_biUnion_finset_le I (fun j => E j w))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j hj => hc j (mem_filter.mp hj).2)).trans ?_
  rw [←Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  have h : (∑ j ∈ I, γ^j.val) ≤ γ^J / (1-γ) := by
    unfold I
    rw [Finset.sum_filter]
    exact geometric_from h0 h1 n J
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ F*H*r)).trans_eq (by ring)

end MAIS.CoinLine.Parity.History

