module

public import SignBudget.JetSeven

@[expose] public section
set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four
open Jets

def slope7 (Q : Bool → Poly) : ℝ := 8/429 * ((Q true).coeff 7 + (Q false).coeff 7)
def intercept7 (Q : Bool → Poly) : ℝ := 8/429 * ((Q true).coeff 7 - (Q false).coeff 7)

private theorem correction7_jet (w : Bool) (Q : Bool → Poly) (j : ℕ) (hj : j < 8) :
    (taylor (point w) (((X:Poly)^2-1)^7*(C (slope7 Q)*X + C (intercept7 Q)))).coeff j =
    (2048/429) * (if j = 7 then (Q w).coeff 7 else 0) := by
  let g := (X+C (point w))^7*(C (slope7 Q)*X+C (intercept7 Q))
  have he : ((X:Poly)^2-1)^7*(C (slope7 Q)*X+C (intercept7 Q)) =
      (X-C (point w))^7*g := by
    unfold g
    rw [← mul_assoc,← mul_pow]
    congr 2
    cases w <;> simp [point] <;> ring
  rw [he,taylor_mul,taylor_pow,taylor_X_sub_C,coeff_X_pow_mul']
  by_cases h : j = 7
  · subst j
    rw [ite_eq_left le_rfl,ite_eq_left rfl,Nat.sub_self,taylor_coeff_zero]
    simp only [g,eval_mul,eval_add,eval_pow,eval_C,eval_X]
    cases w <;> simp only [point, Bool.false_eq_true, ↓reduceIte,slope7,intercept7] <;> ring
  · rw [ite_eq_right h,ite_eq_right (by omega : ¬7 ≤ j)]
    ring

theorem rem7_jet (P : Poly) (Q : Bool → Poly) (w : Bool) (j : ℕ) (hj : j < 8) :
    (taylor (point w) (cut (C (2048/429)*P) -
      remainder7 (slope7 Q) (intercept7 Q))).coeff j =
    (2048/429) * ((taylor (point w) (P-C (point w))).coeff j -
      (if j = 7 then (Q w).coeff 7 else 0)) := by
  have h := taylor_zero_low (endpoint w) hj
  have k := taylor_zero_low
    (dvd_mul_of_dvd_right (endpoint_Z w) (C ((C (2048/429)*P).coeff 16))) hj
  rw [map_sub,coeff_sub,map_mul,taylor_mul,taylor_C,coeff_C_mul] at h
  rw [map_sub,coeff_sub,cut,map_sub,coeff_sub,k,sub_zero,taylor_mul,taylor_C,coeff_C_mul,
    remainder7,map_add,coeff_add,taylor_mul,taylor_C,coeff_C_mul,correction7_jet w Q j hj,
    map_sub,coeff_sub]
  linarith

theorem rem7_limit (h : ℕ → ℝ) (P : ℕ → Poly) (Q : Bool → Poly)
    (hh : ∀ n, 0 < h n) (hz : Tendsto h atTop (𝓝 0))
    (hp : ∀ n, Feasible 4 (P n))
    (hQ : ∀ w j, Tendsto (fun n => (profile7 (P n) w (h n)).coeff j)
      atTop (𝓝 ((Q w).coeff j))) :
    Tendsto (fun n j => (cut (C (2048/429)*P n)).coeff j)
      atTop (𝓝 (remainder7 (slope7 Q) (intercept7 Q)).coeff) := by
  let W := remainder7 (slope7 Q) (intercept7 Q)
  let V (n : ℕ) := cut (C (2048/429)*P n) - W
  have dV (n : ℕ) : (V n).natDegree ≤ 15 :=
    (natDegree_sub_le _ _).trans
      (max_le (cut_deg _ ((natDegree_C_mul_le _ _).trans (hp n).bound)) (remainder7_deg _ _))
  have hlim (w : Bool) (j : ℕ) (hj : j < 8) :
      Tendsto (fun n => (taylor (point w) (V n)).coeff j) atTop (𝓝 0) := by
    have ht := (hQ w j).mul ((direction7_zero w hz).pow (7-j))
    have he : (Q w).coeff j * (0:ℝ)^(7-j) =
        (if j = 7 then (Q w).coeff 7 else 0) := by
      by_cases hj' : j = 7
      · simp [hj']
      · rw [zero_pow (by omega : 7-j ≠ 0),mul_zero,ite_eq_right hj']
    rw [he] at ht
    have h' := (ht.sub_const (if j = 7 then (Q w).coeff 7 else 0)).const_mul (2048/429)
    rw [sub_self,mul_zero] at h'
    apply h'.congr
    intro n
    dsimp only [V,W]
    rw [rem7_jet _ _ _ _ hj,profile7_coeff_low _ _ (hh n) _ (by omega)]
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := two_points (r := 8) (by norm_num : 15 < 2*8) V dV hlim j
  have he := ht.add_const (W.coeff j)
  simpa only [V,coeff_sub,sub_add_cancel,zero_add] using he

end SignBudget.Four
