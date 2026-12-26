module
public import BReflection.WordAction

/-! Sixteen-bit partial sums. A small coefficient is at most 31.
Any 64 multipliers in the same range give at most 64 · 31² < 65536.
The four interleaved streams are transferred to ordinary 64-bit rows
before applying the existing polynomial evaluator. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Short
set_option maxHeartbeats 820000
set_option maxRecDepth 24000

abbrev R : ℕ := 65536
def cell (x i : ℕ) := x / R^i % R
def Small (x b : ℕ) := ∀ i, cell x i ≤ b

theorem head (x : ℕ) : cell x 0 = x%R := by simp [cell]
theorem tail (x i : ℕ) : cell x (i+1) = cell (x/R) i :=
  by simp only [cell,pow_succ',Nat.div_div_eq_div_mul]
theorem small_head {x b : ℕ} (h : Small x b) : x%R ≤ b := by rw [←head];exact h _
theorem small_tail {x b : ℕ} (h : Small x b) : Small (x/R) b :=
  fun i => by rw [←tail];exact h _
theorem small_zero : Small 0 0 := by intro i;simp [cell]

theorem cell_and (x y i : ℕ) : cell (x &&& y) i = cell x i &&& cell y i := by
  simp only [cell,show R = 2^16 by decide,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem small_mask (x : ℕ) {m b : ℕ} (h : Small m b) : Small (x &&& m) b :=
  fun i => by rw [cell_and];exact Nat.le_trans Nat.and_le_right (h i)

theorem mask_ok (n m : ℕ) (h : m+31*R^n = R*m+31) : Small m 31 := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero,mul_one] at h
    have he : m=0 := by unfold R at *;omega
    subst m
    intro i
    simp [cell]
  | succ n ih =>
    rw [pow_succ,←mul_assoc] at h
    have h₁ : m%R = 31 := by unfold R at *;omega
    have h₂ : m/R+31*R^n = R*(m/R)+31 := by unfold R at *;omega
    intro i
    cases i with
    | zero => rw [head,h₁]
    | succ i => rw [tail];exact ih _ h₂ i

theorem separate (a x y : ℕ) (h : a*(x%R)+y%R < R) :
    (a*x+y)%R = a*(x%R)+y%R ∧ (a*x+y)/R = a*(x/R)+y/R := by
  have e : a*x+y=a*(x%R)+y%R+R*(a*(x/R)+y/R) := by
    calc
      a*x+y = a*(x%R+R*(x/R))+(y%R+R*(y/R)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  rw [e]
  unfold R at *
  omega

theorem cell_lin {u v x y : ℕ} (a : ℕ) (hx : Small x u) (hy : Small y v)
    (h : a*u+v < R) (i : ℕ) : cell (a*x+y) i = a*cell x i+cell y i := by
  induction i generalizing x y with
  | zero =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (small_head hx)) (small_head hy)
    simp only [head]
    exact (separate _ _ _ (Nat.lt_of_le_of_lt le h)).1
  | succ i ih =>
    have le := Nat.add_le_add (Nat.mul_le_mul_left a (small_head hx)) (small_head hy)
    rw [tail,(separate _ _ _ (Nat.lt_of_le_of_lt le h)).2,tail,tail]
    exact ih (small_tail hx) (small_tail hy)

theorem small_lin {u v x y : ℕ} (a : ℕ) (hx : Small x u) (hy : Small y v)
    (h : a*u+v < R) : Small (a*x+y) (a*u+v) := by
  intro i
  rw [cell_lin a hx hy h]
  exact Nat.add_le_add (Nat.mul_le_mul_left a (hx i)) (hy i)

theorem ext64 (x y : ℕ) (h : ∀ i, digit x i = digit y i) : x=y := by
  by_cases e : x+y=0
  · omega
  have he : x%B = y%B := by rw [←digit_zero,←digit_zero,h]
  have ht := ext64 (x/B) (y/B) (fun i => by rw [←digit_succ,←digit_succ,h])
  unfold B at *
  omega
termination_by x+y
decreasing_by unfold B at *;omega

def peel (mark j x : ℕ) := (x >>> (16*j)) &&& (65535*mark)

theorem peel_digit {mark : ℕ} (hm : Bound mark 1) (j x i : ℕ) :
    digit (peel mark j x) i = if digit mark i = 1 then cell x (4*i+j) else 0 := by
  have h := digit_lin 65535 hm (bound_zero 0) (by decide) i
  simp only [Nat.add_zero,digit_nil] at h
  rw [peel,digit_and,h]
  by_cases e : digit mark i = 1
  · rw [ite_eq_left e,e,Nat.mul_one,show 65535 = 2^16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    unfold digit cell
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
      Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ B)]
    rw [pow_add,pow_mul R 4 i,show R^4 = B from rfl,pow_mul 2 16 j,Nat.mul_comm (B^i)]
    rfl
  · have e₀ : digit mark i = 0 := by have := hm i;omega
    rw [ite_eq_right e,e₀,Nat.mul_zero,Nat.and_zero]

theorem peel_bound {mark x u : ℕ} (hm : Bound mark 1) (h : Small x u) (j : ℕ) :
    Bound (peel mark j x) u := by
  intro i
  rw [peel_digit hm]
  split
  · exact h _
  · exact Nat.zero_le _

theorem peel_linear {mark x y u v : ℕ} (hm : Bound mark 1)
    (a : ℕ) (hx : Small x u) (hy : Small y v) (h : a*u+v < R) (j : ℕ) :
    peel mark j (a*x+y) = a*peel mark j x+peel mark j y := by
  apply ext64
  intro i
  rw [digit_lin a (peel_bound hm hx j) (peel_bound hm hy j) (lt_trans h (by decide : R<B)),
    peel_digit hm,peel_digit hm,peel_digit hm,cell_lin a hx hy h]
  split <;> simp

def expand (m d z : ℕ) : ℕ :=
  peel m 0 z + (peel m 1 z <<< d) + (peel m 2 z <<< (2*d)) + (peel m 3 z <<< (3*d))

theorem expand_linear {m x y u v : ℕ} (hm : Bound m 1) (d a : ℕ)
    (hx : Small x u) (hy : Small y v) (h : a*u+v < R) :
    expand m d (a*x+y) = a*expand m d x + expand m d y := by
  simp only [expand,peel_linear hm a hx hy h,Nat.shiftLeft_eq]
  ring

theorem expand_zero (m d : ℕ) : expand m d 0 = 0 := by simp [expand,peel]

#print axioms cell_lin
#print axioms expand_linear
end MultiplicationBudget.BReflection.TransferWide.Packet.Short
