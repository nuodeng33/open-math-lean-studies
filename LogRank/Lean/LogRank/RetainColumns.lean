module

public import LogRank.CreditPatterns

/-! A Hamming ball gives a rectangle by repeatedly choosing a
column with few discrepancies. This uses the number of errors,
not the number of possible error locations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {m k n : ℕ}

theorem slight_loss (hm : 0 < m) (hk : 2*k ≤ m) :
    (1:ℝ) ≤ (1 - k/(m:ℝ))^m * 16^k := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : (k:ℝ)/m ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith only [show (2:ℝ)*k ≤ m by exact_mod_cast hk]
  have ha : 0 ≤ (k:ℝ)/m := by positivity
  have h0 : 1 ≤ (1 - k/(m:ℝ)) * (1+2*((k:ℝ)/m)) := by
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hs)]
  have h₁ : exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 4*(1/2:ℝ) by norm_num,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.exp_natCast_mul]
    have hh : exp (1/2) ≤ 2 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hh 4).trans (by norm_num)
  have h₂ : (1+2*((k:ℝ)/m))^m ≤ 16^k := by
    have hh : 1+2*((k:ℝ)/m) ≤ exp (2*((k:ℝ)/m)) := by
      rw [add_comm]
      exact add_one_le_exp _
    apply (pow_le_pow_left₀ (by positivity) hh m).trans
    rw [← Real.exp_natCast_mul,show (m:ℝ)*(2*((k:ℝ)/m)) = (k:ℝ)*2 by field_simp,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h₁ _
  have hh := one_le_pow₀ (n := m) h0
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (by linarith only [hs]) _))

variable {A : Finset X} {B : Finset I} {g : X → I → Bool} {w : Bool}

omit [Fintype X] [Fintype I] in
theorem little_loss (hm : 0 < m) (hb : m ≤ B.card)
    (hh : ∀ x ∈ A, (B.filter fun i => g x i ≠ w).card ≤ k) :
    ∃ i ∈ B, (1 - k/(m:ℝ))*A.card ≤ ((A.filter fun x => g x i = w).card:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : ∑ i ∈ B, ((A.filter fun x => g x i ≠ w).card:ℝ) ≤ ∑ _ ∈ B, k*A.card/(m:ℝ) := by
    simp only [← sum_boole (R := ℝ),sum_const,nsmul_eq_mul]
    rw [sum_comm]
    have hl : ∑ x ∈ A, ((B.filter fun i => g x i ≠ w).card:ℝ) ≤ A.card*(k:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum (s := A) (f := fun x => ((B.filter fun i => g x i ≠ w).card:ℝ))
          (g := fun _ => (k:ℝ)) (fun x hx => by exact_mod_cast hh x hx)
    simp only [sum_boole]
    refine hl.trans ?_
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have hh' : (m:ℝ) ≤ B.card := by exact_mod_cast hb
    linarith only [mul_le_mul_of_nonneg_left hh' (show (0:ℝ) ≤ k*A.card by positivity)]
  obtain ⟨i,hi,he'⟩ := exists_le_of_sum_le (card_pos.mp (hm.trans_le hb)) he
  refine ⟨i,hi,?_⟩
  have hcard := card_filter_add_card_filter_not (s := A) fun x => g x i = w
  have h' : ((A.filter fun x => g x i = w).card:ℝ) +
      (A.filter fun x => g x i ≠ w).card = A.card := by exact_mod_cast hcard
  rw [sub_mul,div_mul_eq_mul_div]
  linarith only [he',h']

omit [Fintype X] [Fintype I] in
theorem iterate (hm : 0 < m) (hk : 2*k ≤ m) (hb : m+n ≤ B.card)
    (hh : ∀ x ∈ A, (B.filter fun i => g x i ≠ w).card ≤ k) :
    ∃ U ⊆ A, ∃ V ⊆ B, (1-k/(m:ℝ))^n*A.card ≤ U.card ∧ V.card=n ∧
      ∀ x ∈ U, ∀ i ∈ V, g x i = w := by
  classical
  induction n generalizing A B with
  | zero => exact ⟨A,Subset.rfl,∅,empty_subset _,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,hc⟩ := little_loss hm (by omega : m ≤ B.card) hh
    let R := A.filter fun x => g x i = w
    have hh' : ∀ x ∈ R, ((B.erase i).filter fun i => g x i ≠ w).card ≤ k :=
      fun x hx => le_trans (card_le_card (by
        intro j hj
        exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩))
        (hh x (mem_filter.mp hx).1)
    obtain ⟨U,hu,V,hv,hl,ht,hs⟩ := ih (by rw [card_erase_of_mem hi];omega) hh'
    have hn : i ∉ V := fun h => (mem_erase.mp (hv h)).1 rfl
    refine ⟨U,hu.trans (filter_subset _ _),insert i V,insert_subset hi
      (hv.trans (erase_subset i B)),?_,by rw [card_insert_of_notMem hn,ht],?_⟩
    · rw [pow_succ,mul_assoc]
      have hle : (k:ℝ)/m ≤ 1 := by
        rw [div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m),one_mul]
        exact_mod_cast (by omega : k ≤ m)
      exact (mul_le_mul_of_nonneg_left hc (pow_nonneg (sub_nonneg.mpr hle) _)).trans hl
    intro x hx j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (mem_filter.mp (hu hx)).2
    exact hs x hx j hj

end LogRank.Angle
