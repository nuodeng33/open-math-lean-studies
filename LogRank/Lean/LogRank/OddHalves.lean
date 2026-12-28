module

public import LogRank.IntegerExpansion

/-! An odd coefficient forces a second odd one. Each side
of a separating bit loses at most one power of two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

def Multiple (c : Bits n → ℤ) (d : ℕ) : Prop :=
  ∀ x, ∃ z : ℤ, W (liftZ c) x = (2:ℝ)^d * z

theorem Multiple.two (hd : Multiple c (d+1)) {x : Bits n} (hx : ¬ (2:ℤ) ∣ c x) :
    ∃ y, y ≠ x ∧ ¬ (2:ℤ) ∣ c y := by
  obtain ⟨z,hz⟩ := hd (fun _ => false)
  simp only [expand,char_zero,one_mul,liftZ,← Int.cast_sum] at hz
  have he : (2:ℤ) ∣ ∑ i, c i := by
    refine ⟨2^d*z,?_⟩
    rw [pow_succ',mul_assoc] at hz
    exact_mod_cast hz
  by_contra! hy
  have hm : (2:ℤ) ∣ ∑ i ∈ univ.erase x, c i :=
    dvd_sum fun i hi => hy i (mem_erase.mp hi).1
  rw [← sum_erase_add _ _ (mem_univ x)] at he
  exact hx ((dvd_add_right hm).mp he)

def part (c : Bits n → ℤ) (i : Fin n) (b : Bool) : Bits n → ℤ :=
  fun y => if y i = b then c y else 0

theorem split (c : Bits n → ℤ) (i : Fin n) (b : Bool) (x : Bits n) :
    2 * W (liftZ (part c i b)) x =
      W (liftZ c) x + (if b then -1 else 1) * W (liftZ c) (plus (digit i) x) := by
  simp only [expand,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [add_char,char_bit]
  cases b <;> cases ht : y i <;> simp [liftZ,part,ht] <;> ring

theorem Multiple.part (hd : Multiple c (d+1)) (i : Fin n) (b : Bool) :
    Multiple (part c i b) d := by
  intro x
  obtain ⟨z,hz⟩ := hd x
  obtain ⟨w,hw⟩ := hd (plus (digit i) x)
  refine ⟨z+(if b then -1 else 1)*w,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [split,hz,hw]
  cases b <;> simp <;> ring

theorem split_size (c : Bits n → ℤ) (i : Fin n) {a b : Bool} (hab : a ≠ b) :
    #(support (liftZ (part c i a))) + #(support (liftZ (part c i b))) =
      #(support (liftZ c)) := by
  have ha (v) : support (liftZ (part c i v)) = (support (liftZ c)).filter
      (fun x => x i = v) := by
    ext x
    by_cases hx : x i = v <;> simp [support,liftZ,part,hx]
  rw [ha,ha]
  have he : (fun x : Bits n => x i = b) = (fun x => ¬ x i = a) := by
    funext x
    cases a <;> cases b <;> cases x i <;> simp_all
  simp_rw [he]
  exact card_filter_add_card_filter_not _

end LogRank.Walsh
