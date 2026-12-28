module

public import LogRank.MatchExpansion

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {g : ℕ}

abbrev PairSet (g : ℕ) := Σ _ : Finset (Fin g), Finset (Fin g)

def omitted (I : Finset (Fin g)) (p : ℕ) : Finset (PairSet g) :=
  (missed I p).sigma fun S => S.powerset

def support (I : Finset (Fin g)) (a : PairSet g) : Finset (Fin g) :=
  a.2 ∪ (I \ a.1)

theorem omitted_card_le (I : Finset (Fin g)) (p : ℕ) :
    (omitted I p).card ≤ 3^I.card := by
  rw [omitted, card_sigma]
  simp only [card_powerset]
  calc
    _ ≤ ∑ S ∈ I.powerset, 2^S.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simpa using sum_pow_mul_eq_add_pow (2:ℕ) 1 I

theorem support_card {I : Finset (Fin g)} {p : ℕ} {a : PairSet g} (h : a ∈ omitted I p) :
    I.card - p ≤ (support I a).card ∧ (support I a).card ≤ I.card := by
  obtain ⟨hs,hu⟩ := mem_sigma.mp h
  obtain ⟨hs', hp⟩ := missed_mem.mp hs
  constructor
  · apply le_trans _ (card_le_card (subset_union_right (s₁ := a.2) (s₂ := I \ a.1)))
    rw [card_sdiff_of_subset hs']
    omega
  exact card_le_card (union_subset ((mem_powerset.mp hu).trans hs') sdiff_subset)

theorem choose_power {b j : ℕ} (h : (b+1)*j ≤ g) :
    (b:ℝ)^j ≤ g.choose j := by
  apply le_trans _ (Nat.pow_le_choose j g)
  apply (le_div_iff₀ (show (0:ℝ) < j.factorial by exact_mod_cast Nat.factorial_pos _)).mpr
  have h' : b*j ≤ g+1-j := by rw [add_mul, one_mul] at h; omega
  have h'' : b^j * j.factorial ≤ (g+1-j)^j := by
    calc
      _ ≤ b^j * j^j := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
      _ = (b*j)^j := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left h' _
  exact_mod_cast h''

theorem support_weight {b p : ℕ} (hb : 1 ≤ b) {I : Finset (Fin g)}
    (hg : (b+1)*I.card ≤ g) {a : PairSet g} (ha : a ∈ omitted I p) :
    (g.choose (support I a).card : ℝ)⁻¹ ^ 2 * 2^(support I a).card ≤
      ((b:ℝ)^(I.card - p))⁻¹ ^ 2 * 2^I.card := by
  obtain ⟨h₁,h₂⟩ := support_card ha
  have hc : (b:ℝ)^(I.card-p) ≤ g.choose (support I a).card :=
    (pow_le_pow_right₀ (show 1 ≤ (b:ℝ) by exact_mod_cast hb) h₁).trans
      (choose_power ((Nat.mul_le_mul_left _ h₂).trans hg))
  have hb' : 0 < (b:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hb
  have hi := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hc) (by positivity)).mpr hc
  gcongr
  norm_num

theorem mass_sum_le {X Y : Type} [Fintype Y] (T : Finset X) (f : X → Y → ℝ)
    {s : ℝ} (hs : ∀ i ∈ T, mass (f i) ≤ s) :
    mass (fun y => ∑ i ∈ T, f i y) ≤ (T.card : ℝ)^2 * s := by
  calc
    _ ≤ ∑ y : Y, (T.card : ℝ) * ∑ i ∈ T, (f i y)^2 := by
      rw [mass, dotProduct]
      refine sum_le_sum fun y _ => ?_
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq] using
        sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => f i y)
    _ = (T.card : ℝ) * ∑ i ∈ T, mass (f i) := by
      rw [← mul_sum, sum_comm]
      simp only [mass, dotProduct, sq]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (fun i => mass (f i)) s hs

end LogRank.Match
