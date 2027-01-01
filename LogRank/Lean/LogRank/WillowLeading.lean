module

public import LogRank.WillowDigits
public import LogRank.WillowScale
public import LogRank.RillEndCoefficient
public import LogRank.RillTransfer

/-! The two-parameter deterministic upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Real Matrix LogRankConjecture RillRun
variable {c : ℝ}

private theorem width (r : ℕ) :
    ∃ W : ℕ, 1 ≤ W ∧ r+1 ≤ 2^(2*W*W) ∧ (W:ℝ) ≤ 2*√(shift r) := by
  let W := ⌊√(shift r)⌋₊+1
  have hh : 1 ≤ shift r := shift_ge (Nat.cast_nonneg r)
  have hh' : 1 ≤ √(shift r) := Real.one_le_sqrt.mpr hh
  refine ⟨W,Nat.succ_pos _,?_,?_⟩
  · have hx : √(shift r) ≤ (W:ℝ) := by
      rw [show (W:ℝ) = (⌊√(shift r)⌋₊:ℝ)+1 by unfold W;push_cast;rfl]
      exact (Nat.lt_floor_add_one _).le
    have ht : shift r ≤ (W:ℝ)^2 := (Real.sqrt_le_iff.mp hx).2
    have he : (r:ℝ)+1 ≤ (2:ℝ)^(2*W*W) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      push_cast
      unfold shift at ht
      linarith only [ht,sq_nonneg (W:ℝ),mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (W:ℝ))]
    exact_mod_cast he
  unfold W
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hh',Nat.floor_le (sqrt_nonneg (shift r))]

private theorem log_bound {d B W b e : ℕ} (h : d ≤ B^b*2^(e*W)) :
    log ((d:ℝ)+1) ≤ log ((B:ℝ)^b+1)+(e:ℝ)*W := by
  have he : (d:ℝ) ≤ (B:ℝ)^b*2^(e*W) := by exact_mod_cast h
  have hh : 1 ≤ (2:ℝ)^(e*W) := one_le_pow₀ (by norm_num)
  have ht : (d:ℝ)+1 ≤ ((B:ℝ)^b+1)*2^(e*W) := by
    rw [add_mul,one_mul]
    exact add_le_add he hh
  apply (Real.log_le_log (by positivity) ht).trans
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (by linarith only [Real.log_two_lt_d9]))

/-- A single constant works for every rank, price and finite pair of input sets. -/
theorem leading (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ A : ℝ, Affordable f A →
          log ((detCommComplexity f:ℝ)+1) ≤ C*√(shift r) + c*profile (A^2) := by
  obtain ⟨n,hn,hn'⟩ := coefficient_lt hc
  obtain ⟨m,hm⟩ := scaled hn (Square.Fast.Brook.Rill.window_inverse hn)
  have ha : 4 ≤ input n := by
    unfold input
    have hh : 1 ≤ (n-1)^4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hb : 1 ≤ output n := by
    change 0 < 64*(n+4)^2
    positivity
  obtain ⟨D,hD,hd⟩ := digits ha hb m
  refine ⟨D+2*extra n,by positivity,?_⟩
  intro r X Y _ _ f hf A hA
  obtain ⟨W,hw,hr,hw'⟩ := width r
  obtain ⟨p,s,B,hp,h,hprice,hg⟩ := hd (A^2) (sq_nonneg _)
  have hl := hm p s B hp h W r hw hr X Y f hf A hA hprice
  apply (log_bound hl).trans
  have h₁ := mul_le_mul_of_nonneg_right hn'.le
    (show 0 ≤ profile (A^2) by unfold profile;positivity)
  have h₂ := mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (extra n) (α := ℝ))
  have h₃ : D ≤ D*√(shift r) :=
    le_mul_of_one_le_right hD (Real.one_le_sqrt.mpr (shift_ge (Nat.cast_nonneg r)))
  linarith only [hg,h₁,h₂,h₃]

end LogRank.Willow
