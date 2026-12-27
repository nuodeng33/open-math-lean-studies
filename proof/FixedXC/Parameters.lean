module

public import FixedXC.Compression

/-! Block sizes and separation parameters. All choices are uniform in the input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {r n : ℕ}

def mult (r s : ℕ) : ℕ :=
  s * ((r+1)^r * (r*r*(1 + ((1+r)+(1+r)))) + r*(1+r)) + 1

def side (r s : ℕ) := mult r s ^ (r+1)

def many (r s : ℕ) := ((r+1)*mult r s) ^ r

lemma mult_pos (r s : ℕ) : 0 < mult r s := Nat.succ_pos _

lemma side_pos (r s : ℕ) : 0 < side r s := pow_pos (mult_pos _ _) _

lemma many_pos (r s : ℕ) : 0 < many r s := pow_pos (Nat.mul_pos (Nat.succ_pos _) (mult_pos _ _)) _

theorem budget_le (r s : ℕ) :
    s * budget (side r s) (side r s) r (many r s) ≤ side r s * side r s := by
  let a := mult r s
  let t := side r s
  have hpow : 1 ≤ a^r := Nat.one_le_pow r _ (mult_pos _ _)
  have hm : many r s = (r+1)^r * a^r := by unfold many; rw [mul_pow]
  have ht : t = a^r * a := pow_succ _ _
  calc
    _ = t * (s * (((r+1)^r * a^r) * (r*r*(1 + ((1+r)+(1+r)))) + r*(1+r))) := by
      rw [hm]
      unfold budget
      dsimp only [t]
      ring
    _ ≤ t * (s * (((r+1)^r * a^r) * (r*r*(1 + ((1+r)+(1+r)))) + a^r*(r*(1+r)))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hpow) _))
    _ ≤ t * (a^r * a) := by
      refine Nat.mul_le_mul_left _ ?_
      calc
        _ = a^r * (s * ((r+1)^r * (r*r*(1 + ((1+r)+(1+r)))) + r*(1+r))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = _ := congrArg (t * ·) ht.symm

def jump (r : ℕ) : ℕ := 2*(r+1)*(r+1)

lemma jump_gt (r : ℕ) : 1 < (jump r : ℝ) := by
  unfold jump
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

lemma jump_large (r : ℕ) : 4*r ≤ (jump r : ℝ) * jump r := by
  have h := jump_gt r
  have z : 4*r ≤ (jump r : ℝ) := by
    unfold jump
    push_cast
    nlinarith
  exact z.trans (le_mul_of_one_le_right (zero_le_one.trans h.le) h.le)

lemma jump_square (r : ℕ) : 2*(r : ℝ)*r ≤ jump r := by
  unfold jump
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

def stride (r : ℕ) := jump r * jump r + 1

lemma stride_pos (r : ℕ) : 0 < stride r := Nat.succ_pos _

lemma Rapid.distant {A : Fin n → Row r} (h : Rapid 2 A)
    {a b : Fin r} (hab : a < b) (l : ℕ) (i j : Fin n) (hij : i.val + l ≤ j.val) :
    (l+1 : ℝ) * (A i b / A i a) ≤ A j b / A j a := by
  have step {x y} (hxy : x < y) : 2 * (A x b / A x a) ≤ A y b / A y a := by
    have hx := h.1 x a
    have hy := h.1 y a
    field_simp
    linarith only [h.2 x y hxy a b hab]
  induction l generalizing j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    rcases (show i ≤ j from hij).eq_or_lt with rfl|lt
    · exact le_rfl
    · exact (le_mul_of_one_le_left (div_pos (h.1 _ _) (h.1 _ _)).le (by norm_num : (1:ℝ) ≤ 2)).trans
        (step lt)
  | succ l ih =>
    let z : Fin n := ⟨i.val+l,by omega⟩
    have hz : z < j := Fin.lt_def.mpr (by dsimp [z]; omega)
    have h₁ := ih z le_rfl
    have h₂ := step hz
    have hp := div_pos (h.1 i b) (h.1 i a)
    push_cast
    linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hp.le]

def sparse (m r : ℕ) (i : Fin m) : Fin (m * stride r) :=
  ⟨i.val * stride r, Nat.mul_lt_mul_of_pos_right i.isLt (stride_pos _)⟩

theorem sparse_inj (m r : ℕ) : Function.Injective (sparse m r) :=
  (show StrictMono (sparse m r) from fun _ _ h =>
    Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right h (stride_pos _))).injective

theorem Rapid.amplify {m : ℕ} {A : Fin (m * stride r) → Row r} (h : Rapid 2 A) :
    Rapid ((jump r:ℝ) * jump r) (A ∘ sparse m r) := by
  refine ⟨fun _ _ => h.1 _ _,fun i j hij a b hab => ?_⟩
  have gap : (sparse m r i).val + jump r * jump r ≤ (sparse m r j).val := by
    have hs := Nat.mul_le_mul_right (stride r) (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hs
    exact (Nat.add_le_add_left (Nat.le_succ _) _).trans hs
  have cmp := h.distant hab _ _ _ gap
  have hp := h.1 (sparse m r i) a
  have hq := h.1 (sparse m r j) a
  dsimp only [Function.comp_apply]
  push_cast at cmp
  field_simp at cmp
  linarith only [cmp,mul_pos (h.1 (sparse m r i) b) hq]

end FixedXC
