import ARealIndexLocal.ActualSaddles
import AQuadricTransfer.RealCount

namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Set Finset
open scoped BigOperators
noncomputable section

private def discBox (r11Set : Set ℝ) : Label → Set ℝ
  | .inl 0 => Set.Ioo 1 2
  | .inl 1 => Set.Ioo (-(1/100 : ℝ)) (1/100)
  | .inl 2 => Set.Ioo (-(1/100 : ℝ)) (1/100)
  | .inr (.inl i) => if i.val = 11 then Set.Ioo 1 2 else Set.Ioo (-(1/100 : ℝ)) (1/100)
  | .inr (.inr j) => if j.val = 11 then r11Set else Set.Ioo (-(1/100 : ℝ)) (1/100)

private lemma discBox_infinite {r11Set : Set ℝ} (hr : r11Set.Infinite) :
    ∀ i : Label, (discBox r11Set i).Infinite := by
  intro i
  rcases i with k | (i | j)
  · fin_cases k <;> exact Set.Ioo_infinite (by norm_num)
  · dsimp [discBox]; split <;> exact Set.Ioo_infinite (by norm_num)
  · dsimp [discBox]; split
    · exact hr
    · exact Set.Ioo_infinite (by norm_num)

private lemma abs_mul_le_of_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) (le_trans (abs_nonneg x) hx)

private lemma abs_pow_le_one {x : ℝ} (n : ℕ) (hx : |x| ≤ 1) : |x ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx

private lemma box_bounds {r11Set : Set ℝ} {d : Input ℝ}
    (hd : value d ∈ Set.pi Set.univ (discBox r11Set)) :
    1 < d.κ ∧ d.κ < 2 ∧
    |d.a| ≤ 1/100 ∧ |d.b| ≤ 1/100 ∧
    1 < d.S 11 ∧ d.S 11 < 2 ∧
    |d.S 3| ≤ 1/100 ∧ |d.S 5| ≤ 1/100 ∧ |d.S 6| ≤ 1/100 ∧ |d.S 7| ≤ 1/100 ∧
    |d.S 8| ≤ 1/100 ∧ |d.S 9| ≤ 1/100 ∧ |d.S 10| ≤ 1/100 ∧ |d.S 12| ≤ 1/100 ∧
    |d.S 13| ≤ 1/100 ∧ |d.S 14| ≤ 1/100 ∧
    |d.R 13| ≤ 1/100 ∧ |d.R 14| ≤ 1/100 ∧ |d.R 15| ≤ 1/100 ∧
    d.R 11 ∈ r11Set := by
  have hκ : d.κ ∈ Set.Ioo (1 : ℝ) 2 := hd (.inl 0) (Set.mem_univ _)
  have ha : d.a ∈ Set.Ioo (-(1/100 : ℝ)) (1/100) := hd (.inl 1) (Set.mem_univ _)
  have hb : d.b ∈ Set.Ioo (-(1/100 : ℝ)) (1/100) := hd (.inl 2) (Set.mem_univ _)
  have hS : ∀ i : Fin 15, d.S i.val ∈ (if i.val = 11 then Set.Ioo (1:ℝ) 2 else Set.Ioo (-(1/100:ℝ)) (1/100)) :=
    fun i => hd (.inr (.inl i)) (Set.mem_univ _)
  have hR : ∀ j : Fin 16, d.R j.val ∈ (if j.val = 11 then r11Set else Set.Ioo (-(1/100:ℝ)) (1/100)) :=
    fun j => hd (.inr (.inr j)) (Set.mem_univ _)
  have hS11 : d.S 11 ∈ Set.Ioo (1 : ℝ) 2 := by simpa using hS ⟨11, by decide⟩
  have hR11 : d.R 11 ∈ r11Set := by simpa using hR ⟨11, by decide⟩
  have abs_of_Ioo : ∀ {x : ℝ}, x ∈ Set.Ioo (-(1/100 : ℝ)) (1/100) → |x| ≤ 1/100 :=
    fun hx => (abs_lt.mpr hx).le
  refine ⟨hκ.1, hκ.2, abs_of_Ioo ha, abs_of_Ioo hb, hS11.1, hS11.2,
    abs_of_Ioo (by simpa using hS ⟨3, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨5, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨6, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨7, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨8, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨9, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨10, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨12, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨13, by decide⟩),
    abs_of_Ioo (by simpa using hS ⟨14, by decide⟩),
    abs_of_Ioo (by simpa using hR ⟨13, by decide⟩),
    abs_of_Ioo (by simpa using hR ⟨14, by decide⟩),
    abs_of_Ioo (by simpa using hR ⟨15, by decide⟩),
    hR11⟩

private lemma box_core_estimates {r11Set : Set ℝ} {d : Input ℝ}
    (hd : value d ∈ Set.pi Set.univ (discBox r11Set)) :
    1/2 < d.T ∧ d.T < 3 ∧ |d.B| ≤ 10 ∧ |d.M| ≤ 10 ∧ |d.A - d.R 11| ≤ 10 ∧ |d.middle| ≤ 21 := by
  obtain ⟨hκ1, hκ2, ha, hb, hS11_1, hS11_2, hS3, hS5, hS6, hS7, hS8, hS9, hS10, hS12, hS13, hS14,
    hR13, hR14, hR15, _⟩ := box_bounds hd
  have ha1 : |d.a| ≤ 1 := by linarith
  have hb1 : |d.b| ≤ 1 := by linarith
  have hS11a : |d.S 11| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |d.S 13 * d.a| ≤ 1/100 := (abs_mul_le_of_le hS13 ha1).trans (by norm_num)
  have h2 : |d.S 14 * d.b| ≤ 1/100 := (abs_mul_le_of_le hS14 hb1).trans (by norm_num)
  have h3 : |d.a * d.b| ≤ 1/100 := (abs_mul_le_of_le ha hb1).trans (by norm_num)
  have hT1 : 1/2 < d.T := by
    unfold Input.T
    have s1 := abs_le.mp h1; have s2 := abs_le.mp h2; have s3 := abs_le.mp h3
    linarith
  have hT2 : d.T < 3 := by
    unfold Input.T
    have s1 := abs_le.mp h1; have s2 := abs_le.mp h2; have s3 := abs_le.mp h3
    linarith
  have hB : |d.B| ≤ 10 := by
    unfold Input.B
    have t1 := abs_le.mp (abs_mul_le_of_le hS10 hb1)
    have t2 := abs_le.mp ((abs_mul_le_of_le hS11a (abs_mul_le_of_le ha ha1)).trans (by norm_num : (2:ℝ) * (1/100 * 1) ≤ 1))
    have t3 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS12 ha1) hb1)
    have t4 := abs_le.mp (abs_mul_le_of_le hS13 (abs_pow_le_one 3 ha1))
    have t5 := abs_le.mp (abs_mul_le_of_le hS13 (abs_pow_le_one 2 hb1))
    have t6 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS14 (abs_pow_le_one 2 ha1)) hb1)
    have t7 := abs_le.mp (abs_mul_le_of_le hS9 ha1)
    have t8 := abs_le.mp (abs_mul_le_of_le (abs_pow_le_one 3 ha1) hb)
    have t9 := abs_le.mp (abs_pow_le_one 3 hb1)
    have t10 := abs_le.mp hS7
    have t2' : |d.S 11 * d.a ^ 2| ≤ 1 := by simpa [sq] using (abs_mul_le_of_le hS11a (abs_mul_le_of_le ha ha1)).trans (by norm_num : (2:ℝ) * (1/100 * 1) ≤ 1)
    have t2s := abs_le.mp t2'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hM : |d.M| ≤ 10 := by
    unfold Input.M
    have p1 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS10 (abs_pow_le_one 2 ha1)) hb1)
    have p2 := abs_le.mp ((abs_mul_le_of_le hS11a (abs_pow_le_one 4 ha1)).trans (by norm_num : (2:ℝ) * 1 ≤ 2))
    have p3 := abs_le.mp ((abs_mul_le_of_le (abs_mul_le_of_le hS11a ha) (abs_pow_le_one 2 hb1)).trans (by norm_num : (2:ℝ) * (1/100) * 1 ≤ 1/10))
    have p4 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS12 (abs_pow_le_one 3 ha1)) hb1)
    have p5 := abs_le.mp (abs_mul_le_of_le hS12 (abs_pow_le_one 3 hb1))
    have p6 := abs_le.mp (abs_mul_le_of_le hS13 (abs_pow_le_one 5 ha1))
    have p7 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS13 (abs_pow_le_one 2 ha1)) (abs_pow_le_one 2 hb1))
    have p8 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS14 (abs_pow_le_one 4 ha1)) hb1)
    have p9 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS14 ha1) (abs_pow_le_one 3 hb1))
    have p10 := abs_le.mp (abs_mul_le_of_le hS5 ha1)
    have p11 := abs_le.mp (abs_mul_le_of_le hS6 hb1)
    have p12 := abs_le.mp (abs_mul_le_of_le hS7 (abs_pow_le_one 2 ha1))
    have p13 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hS8 ha1) hb1)
    have p14 := abs_le.mp (abs_mul_le_of_le hS9 (abs_pow_le_one 3 ha1))
    have p15 := abs_le.mp (abs_mul_le_of_le hS9 (abs_pow_le_one 2 hb1))
    have p16 := abs_le.mp (abs_mul_le_of_le (abs_pow_le_one 5 ha1) hb)
    have p17 := abs_le.mp (abs_mul_le_of_le (abs_pow_le_one 2 ha1) (abs_mul_le_of_le hb (abs_pow_le_one 2 hb1)))
    have p17' : |d.a ^ 2 * d.b ^ 3| ≤ 1/100 := by
      have hbq : d.b ^ 3 = d.b * d.b ^ 2 := by ring
      rw [hbq]
      exact (abs_mul_le_of_le (abs_pow_le_one 2 ha1) (abs_mul_le_of_le hb (abs_pow_le_one 2 hb1))).trans (by norm_num)
    have p17s := abs_le.mp p17'
    have p18 := abs_le.mp hS3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hA : |d.A - d.R 11| ≤ 10 := by
    have hAeq : d.A - d.R 11 = -(d.R 13 * d.S 14) + d.R 13 * d.a - d.R 14 * d.S 13 + d.R 14 * d.b -
        d.R 15 * d.S 12 + d.R 15 * d.S 14 ^ 2 - d.R 15 * d.S 14 * d.a := by unfold Input.A; ring
    rw [hAeq]
    have q1 := abs_le.mp (abs_mul_le_of_le hR13 (by linarith : |d.S 14| ≤ 1))
    have q2 := abs_le.mp (abs_mul_le_of_le hR13 ha1)
    have q3 := abs_le.mp (abs_mul_le_of_le hR14 (by linarith : |d.S 13| ≤ 1))
    have q4 := abs_le.mp (abs_mul_le_of_le hR14 hb1)
    have q5 := abs_le.mp (abs_mul_le_of_le hR15 (by linarith : |d.S 12| ≤ 1))
    have q6 := abs_le.mp (abs_mul_le_of_le hR15 (abs_pow_le_one 2 (by linarith : |d.S 14| ≤ 1)))
    have q7 := abs_le.mp (abs_mul_le_of_le (abs_mul_le_of_le hR15 (by linarith : |d.S 14| ≤ 1)) ha1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmid : |d.middle| ≤ 21 := by
    unfold Input.middle
    have hκa : |d.κ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have s1 := abs_le.mp (abs_mul_le_of_le hκa hB)
    have s2 := abs_le.mp hR15
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hT1, hT2, hB, hM, hA, hmid⟩

/-- Non-vacuity of the positive-discriminant (cylinder) branch on `actualFullOpen ≠ 0`,
    exhibiting a real input with `0 < d.disc`, index sum `-4`, and at least 4 genuine saddles. -/
theorem actual_pos_disc_nonvacuous :
    ∃ d : Input ℝ, specialize d actualFullOpen ≠ 0 ∧ 0 < d.disc ∧
      ∃ hfin : {p : ℝ × ℝ × ℝ | isSaddle d p}.Finite, 4 ≤ hfin.toFinset.card := by
  obtain ⟨d, hd, hop⟩ := actualFullOpen_meets_box (discBox (Set.Ioo 10000 20000))
    (discBox_infinite (Set.Ioo_infinite (by norm_num)))
  obtain ⟨hκ1, hκ2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR11⟩ := box_bounds hd
  obtain ⟨hT1, hT2, _, hM, hA, _⟩ := box_core_estimates hd
  have hdisc : 0 < d.disc := by
    have hA_big : 9000 < d.A := by linarith [(abs_le.mp hA).1, hR11.1]
    have hoff : d.offset < 0 := by
      unfold Input.offset
      have hκ2 : d.κ ^ 2 < 4 := by nlinarith
      have hκ3 : d.κ ^ 3 < 8 := by rw [show d.κ ^ 3 = d.κ ^ 2 * d.κ by ring]; nlinarith
      have hκ2M : d.κ ^ 2 * d.M ≤ 40 := by
        have hM2 := (abs_le.mp hM).2
        nlinarith [sq_nonneg d.κ]
      nlinarith
    unfold Input.disc
    nlinarith [sq_nonneg d.middle]
  exact ⟨d, hop, hdisc, (actual_saddle_set_card_lower d hop).1 hdisc⟩

/-- Non-vacuity of the negative-discriminant (two-disk) branch on `actualFullOpen ≠ 0`,
    exhibiting a real input with `d.disc < 0` and at least 1 genuine saddle on each `sg^2 = 1` branch. -/
theorem actual_neg_disc_nonvacuous :
    ∃ d : Input ℝ, specialize d actualFullOpen ≠ 0 ∧ d.disc < 0 ∧
      ∀ sg : ℝ, sg ^ 2 = 1 →
        ∃ hfin : (diskSaddleSet d sg).Finite, 1 ≤ hfin.toFinset.card := by
  obtain ⟨d, hd, hop⟩ := actualFullOpen_meets_box (discBox (Set.Ioo (-20000) (-10000)))
    (discBox_infinite (Set.Ioo_infinite (by norm_num)))
  obtain ⟨hκ1, hκ2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR11⟩ := box_bounds hd
  obtain ⟨hT1, _, _, hM, hA, hmid⟩ := box_core_estimates hd
  have hdisc : d.disc < 0 := by
    have hA_neg : d.A < -9000 := by linarith [(abs_le.mp hA).2, hR11.2]
    have hoff : 8000 < d.offset := by
      unfold Input.offset
      have hκ3 : 0 < d.κ ^ 3 := by positivity
      have hκ2M : -40 ≤ d.κ ^ 2 * d.M := by
        have hM1 := (abs_le.mp hM).1
        have hκ2 : d.κ ^ 2 < 4 := by nlinarith
        nlinarith [sq_nonneg d.κ]
      nlinarith
    have hmid2 : d.middle ^ 2 < 500 := by
      have hm := abs_le.mp hmid
      nlinarith
    unfold Input.disc
    nlinarith
  exact ⟨d, hop, hdisc, (actual_saddle_set_card_lower d hop).2 hdisc⟩

end
end MultiplicationBudget.ARealIndexLocal
