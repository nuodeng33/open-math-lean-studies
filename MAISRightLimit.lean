module

public import MAISAlignmentFrontier
public import Mathlib.Topology.Order.Monotone

@[expose] public section

/-! Clipped projections, Theorem 3: the actual frontier and width-one jump.
The error bound avoids interchanging a limit and an expectation. -/
open MeasureTheory Set Filter
open scoped Topology BigOperators Interval
namespace MAIS.AlignmentFrontier.Jump
noncomputable section

def rightLoss (m k : ℕ) (s : ℝ) : ℝ := sSup (frontier m k s '' Ioi 0)

theorem frontier_antitone (m k : ℕ) (s : ℝ) : Antitone (frontier m k s) := by
  intro δ ε h
  let z : Parameters m k := ⟨0, 0, 0, 0⟩
  apply le_csInf
  · exact ⟨populationLoss s z, z, fun _ => Or.inl rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine csInf_le (frontier_bddBelow m k s ε) ⟨p, ?_, rfl⟩
    intro j
    rcases hp j with hz|⟨i,hi⟩
    · exact Or.inl hz
    · exact Or.inr ⟨i, (mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-δ)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hi⟩

theorem right_limit (m k : ℕ) (s : ℝ) :
    Tendsto (frontier m k s) (𝓝[>] 0) (𝓝 (rightLoss m k s)) :=
  (frontier_antitone m k s).tendsto_nhdsGT 0

theorem right_le {m k : ℕ} {s c : ℝ} (h : ∀ δ > 0, frontier m k s δ ≤ c) :
    rightLoss m k s ≤ c := by
  apply csSup_le ((Set.nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image _)
  rintro _ ⟨δ,hδ,rfl⟩
  exact h δ hδ

def risk {m k : ℕ} (s : ℝ) (p : Parameters m k) (i : Fin m) : ℝ :=
  ∫ x, squaredError p x i ∂inputLaw m s

theorem trueRisk {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : Parameters m k) (i : Fin m)
    (h : ∀ x ∈ Icc (0 : Fin m → ℝ) 1, reconstruct p x i = x i) :
    risk s p i = 0 := by
  unfold risk
  calc
    _ = ∫ _ : Fin m → ℝ, (0:ℝ) ∂inputLaw m s := by
      apply integral_congr_ae
      filter_upwards [inputLaw_ae_unit m hs hs'] with x hx
      simp [squaredError, h x hx]
    _ = _ := by simp

theorem meanRisk {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : Parameters m k) (i : Fin m)
    (h : ∀ x ∈ Icc (0 : Fin m → ℝ) 1, reconstruct p x i = (1-s)/2) :
    risk s p i = variance s := by
  unfold risk
  calc
    _ = ∫ x, (x i - (1-s)/2)^2 ∂inputLaw m s := by
      apply integral_congr_ae
      filter_upwards [inputLaw_ae_unit m hs hs'] with x hx
      simp [squaredError, h x hx]
    _ = _ := by
      rw [marginal_integral hs hs' i (f := fun x => (x - (1-s)/2)^2) (by fun_prop),
          integral_constant_prediction hs hs']
      ring

theorem pairRisk {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : Parameters m k) (i j : Fin m) (hij : i ≠ j)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (h : ∀ x ∈ Icc (0 : Fin m → ℝ) 1, squaredError p x i + squaredError p x j = f (x i) (x j)) :
    risk s p i + risk s p j = pairExpectation s f := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold risk
    rw [← integral_add (input_integrable hs hs' (continuous_squaredError p i))
      (input_integrable hs hs' (continuous_squaredError p j)),
      ← integral_pair_mixture hs hs' hf, ← integral_pair_eval hs hs' i j hij hf]
    apply integral_congr_ae
    filter_upwards [inputLaw_ae_unit (n+1) hs hs'] with x hx
    exact h x hx

def singlePair (e x y : ℝ) : ℝ :=
  (x - relu (x - e*y))^2 + (y - relu (y - x/e))^2

theorem single_cont (e : ℝ) : Continuous (Function.uncurry (singlePair e)) := by
  unfold Function.uncurry singlePair relu
  fun_prop

theorem single_error {e x y : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hy : y ∈ Icc 0 1) :
    singlePair e x y ≤ e^2 + y^2 := by
  have h0 : 0 ≤ e*y := mul_nonneg he.le hy.1
  have h1 : e*y ≤ e := mul_le_of_le_one_right he.le hy.2
  have h2 : 0 ≤ x/e := div_nonneg hx he.le
  unfold singlePair relu
  apply add_le_add
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (max_le hx (by linarith)))
      (sub_le_iff_le_add'.mpr (by linarith [le_max_right (0 : ℝ) (x-e*y)])) 2
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (max_le hy.1 (by linarith)))
      (sub_le_self _ (le_max_left _ _)) 2

theorem single_bound {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    pairExpectation s (singlePair e) ≤ (1-s)^2 / 3 + e^2 := by
  have hA : (∫ x in (0:ℝ)..1, singlePair e x 0) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume) (E := ℝ))
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp [singlePair, relu, max_eq_right hx.1, max_eq_left (neg_nonpos.mpr (div_nonneg hx.1 he.le))]
  have hB : (∫ y in (0:ℝ)..1, singlePair e 0 y) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume) (E := ℝ))
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    simp [singlePair, relu, max_eq_right hy.1, max_eq_left (neg_nonpos.mpr (mul_nonneg he.le hy.1))]
  have hc : Continuous (fun x => ∫ y in (0:ℝ)..1, singlePair e x y) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) (single_cont e) isCompact_Icc
  have hd : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, singlePair e x y) ≤ e^2 + 1/3 := by
    calc
      _ ≤ ∫ _x in (0:ℝ)..1, (e^2 + 1/3) := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro x hx
        have hcx : Continuous (singlePair e x) := by unfold singlePair relu; fun_prop
        calc
          _ ≤ ∫ y in (0:ℝ)..1, (e^2+y^2) :=
              intervalIntegral.integral_mono_on zero_le_one
                (hcx.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)
                (fun y hy => single_error he hx.1 hy)
          _ = _ := by
            rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
              (by apply Continuous.intervalIntegrable; fun_prop), integral_pow,
              intervalIntegral.integral_const]
            norm_num
      _ = _ := by simp
  have hq : (1-s)^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  rw [pairExpectation, hA, hB, show singlePair e 0 0 = 0 by simp [singlePair, relu] ]
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (1-s)),
    mul_le_mul_of_nonneg_right hq (sq_nonneg e)]

def single {m : ℕ} (s e : ℝ) (i j : Fin m) : Parameters m 1 :=
  ⟨fun _ a => (if i = a then 1 else 0) + (if j = a then -e else 0),
   fun _ => e, fun a _ => if a = i then 1 else if a = j then -1/e else 0,
   fun a => if a = i then -e else if a = j then 1 else (1-s)/2⟩

theorem single_ok {m : ℕ} {s δ e : ℝ} (i j : Fin m) (hij : i ≠ j)
    (hδ : 0 < δ) (he : e^2 ≤ δ) : Admissible δ (single s e i j) := by
  intro a
  refine Or.inr ⟨i, ?_⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)]
  · simp [single, hij, hij.symm]
    nlinarith [mul_nonneg hδ.le (sq_nonneg e)]
  · intro b hb hbj
    simp [single, (Finset.mem_erase.mp hb).1.symm, hbj.symm]

theorem single_reconstruct {m : ℕ} {s e : ℝ} (he : 0 < e)
    (i j : Fin m) (hij : i ≠ j) {x : Fin m → ℝ} (hx : x ∈ Icc 0 1) :
    squaredError (single s e i j) x i + squaredError (single s e i j) x j =
      singlePair e (x i) (x j) := by
  have h0 : 0 ≤ x i + -e * x j + e := by
    nlinarith [show 0 ≤ x i from hx.1 i, show x j ≤ 1 from hx.2 j]
  have hh : hidden (single s e i j) x 0 = x i + -e * x j + e := by
    simp only [hidden, single, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, relu, max_eq_right h0]
  have h1 : reconstruct (single s e i j) x i = relu (x i - e * x j) := by
    rw [reconstruct, Fin.sum_univ_one, hh]
    congr 1
    simp [single]
    ring
  have h2 : reconstruct (single s e i j) x j = relu (x j - x i / e) := by
    rw [reconstruct, Fin.sum_univ_one, hh]
    congr 1
    simp [single, hij.symm]
    field_simp
    ring
  rw [squaredError, squaredError, h1, h2, singlePair]

theorem single_loss {m : ℕ} {s e : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 < e)
    (i j : Fin m) (hij : i ≠ j) :
    populationLoss s (single s e i j) =
      ((m-2 : ℕ) : ℝ) * variance s + pairExpectation s (singlePair e) := by
  let p := single s e i j
  let r := risk s p
  let u := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hu : u.card = m-2 := by
    rw [show u = (Finset.univ.erase i).erase j from rfl,
        Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    omega
  have hr : (∑ a ∈ u, r a) = ((m-2 : ℕ) : ℝ) * variance s := by
    have hm : 0 ≤ (1-s)/2 := by linarith
    calc
      _ = ∑ _ ∈ u, variance s := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨haj,hrem⟩ := Finset.mem_erase.mp ha
        have hai := (Finset.mem_erase.mp hrem).1
        apply meanRisk hs hs'
        intro x _
        simp [p, reconstruct, single, hai, haj, relu, max_eq_right hm]
      _ = _ := by simp [hu]
  have hpair : r i + r j = pairExpectation s (singlePair e) :=
    pairRisk hs hs' p i j hij _ (single_cont e) (fun _ hx => single_reconstruct he i j hij hx)
  rw [loss_sum hs hs']
  change (∑ a, r a) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj, hr]
  linarith

theorem width_one {m : ℕ} {s δ : ℝ} (hm : 2 ≤ m) (hs : 0 < s) (hs' : s < 1)
    (hδ : 0 < δ) :
    frontier m 1 s δ ≤ ((m-2 : ℕ) : ℝ) * variance s + (1-s)^2/3 := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  by_contra! h
  let gap := frontier m 1 s δ - (((m-2 : ℕ) : ℝ) * variance s + (1-s)^2/3)
  have hg : 0 < gap := sub_pos.mpr h
  let e := min (1/2) (min δ gap)
  have he : 0 < e := lt_min (by norm_num) (lt_min hδ hg)
  have he' : e < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsq : e^2 < e := by nlinarith
  have hsδ := hsq.trans_le ((min_le_right _ _).trans (min_le_left δ gap))
  have hsg := hsq.trans_le ((min_le_right _ _).trans (min_le_right δ gap))
  have hf : frontier m 1 s δ ≤ populationLoss s (single s e i j) :=
    csInf_le (frontier_bddBelow m 1 s δ) ⟨_, single_ok i j hij hδ hsδ.le, rfl⟩
  rw [single_loss hs.le hs'.le he i j hij] at hf
  unfold gap at hsg
  linarith [single_bound he hs.le hs'.le]

/-- Theorem 3, k = 1: the right limit and an upper bound; `3/7 < s` suffices for a strict jump. -/
theorem theorem3_one {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) (hs' : s < 1) :
    Tendsto (frontier m 1 s) (𝓝[>] 0) (𝓝 (rightLoss m 1 s)) ∧
    rightLoss m 1 s ≤ ((m-2 : ℕ) : ℝ) * variance s + min (variance s) ((1-s)^2/3) ∧
    (3/7 < s → rightLoss m 1 s < frontier m 1 s 0) := by
  have hz : frontier m 1 s 0 = ((m-2 : ℕ) : ℝ) * variance s + variance s := by
    rw [frontier_zero hs.le hs'.le (by decide) (by omega),
        show m-1 = m-2+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  have hc := right_le (fun _ hδ => width_one hm hs hs' hδ)
  refine ⟨right_limit _ _ _, ?_, ?_⟩
  · rw [min_def]
    split
    · rw [← hz]
      exact right_le (fun _ h => frontier_antitone m 1 s h.le)
    · exact hc
  · intro h
    rw [hz]
    apply hc.trans_lt
    apply add_lt_add_right
    unfold variance
    nlinarith [mul_pos (sub_pos.mpr hs') (show 0 < 7*s - 3 by linarith)]

#print axioms right_limit
#print axioms theorem3_one

end
end MAIS.AlignmentFrontier.Jump
