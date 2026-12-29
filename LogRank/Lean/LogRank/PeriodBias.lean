module

public import LogRank.PeriodHalf

/-! A greedy restriction controlling every nonconstant Fourier coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

def Balanced (χ : I → G → ℝ) (H : AddSubgroup G) (S : Finset G) :=
  ∀ i, ¬trivialOn χ H i → |avg S (χ i)| ≤ (1:ℝ)/2

omit [Fintype G] in
theorem bias_count (h : Signs χ) (hs : S.Nonempty) (i : I)
    (hi : (1:ℝ)/2 < |avg S (χ i)|) :
    ∃ V ⊆ S, V.Nonempty ∧ 3 * S.card ≤ 4 * V.card ∧
      ∀ x ∈ V, ∀ y ∈ V, χ i (x+y) = 1 := by
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 1/2 < a * avg S (χ i) := by
    rcases lt_abs.mp hi with hu|hu
    · exact ⟨1,Or.inl rfl,by simpa using hu⟩
    exact ⟨-1,Or.inr rfl,by linarith⟩
  let V := S.filter fun x => χ i x = a
  have hp (x : G) : 2 * (if χ i x = a then (1:ℝ) else 0) = 1 + a * χ i x := by
    rcases h.cases i x with hx|hx <;> rcases ha with rfl|rfl <;> norm_num [hx]
  have hd := sum_congr (s₁ := S) rfl (fun x _ => hp x)
  rw [← Finset.mul_sum,sum_boole,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,← avg_times hs] at hd
  have hl := mul_lt_mul_of_pos_left he (card_real hs)
  have hu : 3 * (S.card:ℝ) ≤ 4 * (V.card:ℝ) := by
    unfold V
    linarith only [hl,hd]
  have hv : 3*S.card ≤ 4*V.card := by exact_mod_cast hu
  have hh := card_pos.mpr hs
  refine ⟨V,filter_subset _ _,card_pos.mp (by omega),hv,?_⟩
  intro x hx y hy
  rw [h.add,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  rcases ha with rfl|rfl <;> norm_num

theorem improve_price {j a b x y : ℕ}
    (h : a^2 ≤ 2^(j+1)*x^2) (he : a=2*b) (hi : 3*x ≤ 4*y) :
    b^2 ≤ 2^j*y^2 := by
  have hl := Nat.pow_le_pow_left hi 2
  have hh := Nat.mul_le_mul_left (2^j) hl
  rw [he,pow_succ 2 j] at h
  linarith only [h,hh,show 0 ≤ 2^j*y^2 from Nat.zero_le _]

end LogRank.Periods
