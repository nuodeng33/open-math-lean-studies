module

public import LogRank.JointAvoidScore

/-! If the two lists cover every address, their scores give a cheap
additive cover for at least one test word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Signal Grid FourTree

variable {X Y Z : Type} {s n K : ℕ} {f : X → Y → Bool}
    {U : Finset (Fin s → X)} {V : Finset (Fin s → Y)}

private theorem avg_finset [Fintype Z] (W : Finset X) (g : X → Z → ℝ) :
    avg (fun z => ∑ i ∈ W, g i z) = ∑ i ∈ W, avg (g i) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

private theorem avg_divide [Fintype Z] (g : Z → ℝ) (r : ℝ) :
    avg (fun z => g z / r) = avg g / r := by
  rw [avg,← sum_div,div_right_comm]
  rfl

private theorem avg_plus [Fintype Z] (g h : Z → ℝ) :
    avg (fun z => g z+h z) = avg g + avg h := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

def listScore (D : Finset (Fin s → Bool)) (z : Fin s → Bool) : ℝ :=
  ∑ w ∈ D, score z w

theorem listScore_nonneg (D : Finset (Fin s → Bool)) (z : Fin s → Bool) :
    0 ≤ listScore D z :=
  sum_nonneg fun w _ => score_nonneg z w

theorem listScore_le {D : Finset (Fin s → Bool)} {w : Fin s → Bool}
    (hw : w ∈ D) (z : Fin s → Bool) : score z w ≤ listScore D z :=
  single_le_sum (fun v _ => score_nonneg z v) hw

theorem listScore_avg (D : Finset (Fin s → Bool)) :
    avg (fun z => listScore D z) = D.card * (5/8:ℝ)^s := by
  unfold listScore
  rw [avg_finset D (fun w z => score z w)]
  simp only [score_avg,sum_const,nsmul_eq_mul]

theorem listScore_bound {W : Finset X} (hW : W.Nonempty)
    {A : X → Finset (Fin s → Bool)} (hA : ∀ x ∈ W, (A x).card ≤ K) :
    avg (fun z => (∑ x ∈ W, listScore (A x) z)/(W.card:ℝ)) ≤ (K:ℝ) * (5/8:ℝ)^s := by
  rw [avg_divide,avg_finset W (fun x z => listScore (A x) z)]
  have hw : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hW)
  rw [div_le_iff₀ hw]
  have h (x : X) (hx : x ∈ W) : avg (fun z => listScore (A x) z) ≤ K * (5/8:ℝ)^s := by
    rw [listScore_avg]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hA x hx)) (by positivity)
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul,mul_comm]

theorem avoid_of_price (hc : Costs f U V n) (hu : U.Nonempty) (hv : V.Nonempty)
    (hp : (2:ℝ)^(2*n) * (K * (5/8:ℝ)^s + K * (5/8:ℝ)^s) < (3/4:ℝ)^s)
    {A : (Fin s → X) → Finset (Fin s → Bool)}
    {B : (Fin s → Y) → Finset (Fin s → Bool)}
    (hA : ∀ x ∈ U, (A x).card ≤ K) (hB : ∀ y ∈ V, (B y).card ≤ K) :
    ∃ x ∈ U, ∃ y ∈ V, RelayGrid.addr f x y ∉ A x ∧ RelayGrid.addr f x y ∉ B y := by
  by_contra! h
  have cover (z : Fin s → Bool) (x : Fin s → X) (hx : x ∈ U) (y : Fin s → Y)
      (hy : y ∈ V) :
      score z (RelayGrid.addr f x y) ≤ listScore (A x) z + listScore (B y) z := by
    by_cases h₀ : RelayGrid.addr f x y ∈ A x
    · exact (listScore_le h₀ z).trans (le_add_of_nonneg_right (listScore_nonneg _ _))
    exact (listScore_le (h x hx y hy h₀) z).trans
      (le_add_of_nonneg_left (listScore_nonneg _ _))
  have hi := avg_le fun z => hc z (fun x => listScore (A x) z)
    (fun y => listScore (B y) z) (fun _ => listScore_nonneg _ _)
    (fun _ => listScore_nonneg _ _) (cover z)
  rw [avg_const,avg_mul_left,avg_plus] at hi
  exact hp.not_ge (hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add (listScore_bound hu hA) (listScore_bound hv hB)) (by positivity)))

theorem score_price (hn : 1 ≤ n) (hs : 44*n ≤ s) (hk : K ≤ 2^(8*n)) :
    (2:ℝ)^(2*n) * (K * (5/8:ℝ)^s + K * (5/8:ℝ)^s) < (3/4:ℝ)^s := by
  have h₁ : (2:ℝ)^(2*n) * (2*K) ≤ 2^(11*n) := by
    calc
      _ ≤ (2:ℝ)^(2*n) * (2^1 * 2^(8*n)) := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (5/6:ℝ)^s ≤ ((5/6:ℝ)^4)^(11*n) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h₃ : (2:ℝ)^(2*n) * (2*K) * (5/6:ℝ)^s < 1 := by
    apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_lt
    rw [← mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  rw [show (5/8:ℝ) = 5/6*(3/4) by norm_num,mul_pow]
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right h₃
    (by positivity : 0 < (3/4:ℝ)^s) |>.trans_eq (one_mul _))
  ring

theorem avoid (hc : Costs f U V n) (hu : U.Nonempty) (hv : V.Nonempty)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hk : K ≤ 2^(8*n))
    {A : (Fin s → X) → Finset (Fin s → Bool)}
    {B : (Fin s → Y) → Finset (Fin s → Bool)}
    (hA : ∀ x ∈ U, (A x).card ≤ K) (hB : ∀ y ∈ V, (B y).card ≤ K) :
    ∃ x ∈ U, ∃ y ∈ V, RelayGrid.addr f x y ∉ A x ∧ RelayGrid.addr f x y ∉ B y :=
  avoid_of_price hc hu hv (score_price hn (by omega) hk) hA hB

end LogRank.JointSelect
