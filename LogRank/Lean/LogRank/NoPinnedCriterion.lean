module

public import LogRank.SignedObstruction

/-! No polynomial in the logarithm of rank suffices with the
actual-column restriction on even one side. The failure holds for
each fixed color, including when the opposite tests are arbitrary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

open Filter

def PolyPinned (b : Bool) : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Restricted f b (A * height (bitMatrix f).rank ^ p)

theorem example_height {n r : ℕ} (hn : 1 ≤ n)
    (hr : r ≤ count (2^n)*rangeSize (2^n)) : height r ≤ 7*n := by
  have ht : 1 ≤ 2^n*2^n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hm : count (2^n) ≤ rangeSize (2^n) := by unfold count rangeSize;omega
  have he : r ≤ 2^(2+4*n) := by
    apply (hr.trans (Nat.mul_le_mul_right _ hm)).trans
    rw [pow_add,Nat.mul_comm 4 n,pow_mul]
    unfold rangeSize
    apply le_of_eq
    ring
  have hv := height_mono he
  rw [show height (2^(2+4*n)) = 2+4*n+1 by rw [height,Nat.log_pow (by decide)]] at hv
  omega

theorem cubic_small (A p : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ 2*(A*(7*n)^p+2)^3+2 < 2^n := by
  let c := 2*(A*7^p+2)^3+2
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (p*3)
    (by norm_num : (1:ℝ) < 2)).const_mul (c:ℝ)
  rw [mul_zero] at h
  obtain ⟨n,hn,hu⟩ := (eventually_ge_atTop (1:ℕ) |>.and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  have hv : (c:ℝ) * ((n:ℝ)^(p*3) / (2:ℝ)^n) < 1 := hu
  rw [← mul_div_assoc,div_lt_one (by positivity)] at hv
  have he : c*n^(p*3) < 2^n := by exact_mod_cast hv
  refine ⟨n,hn,lt_of_le_of_lt ?_ he⟩
  unfold c
  rw [Nat.add_mul,Nat.mul_assoc 2, pow_mul,← mul_pow,mul_pow 7,← Nat.mul_assoc A,Nat.add_mul]
  have hh := Nat.one_le_pow p n hn
  have hx := Nat.one_le_pow 3 (n^p) hh
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    (Nat.add_le_add_left (by omega) _) 3)) (by omega)

theorem not_pinned (b : Bool) : ¬ PolyPinned b := by
  rintro ⟨A,p,h⟩
  obtain ⟨n,hn,he⟩ := cubic_small A p
  obtain ⟨f,hr,_,_,hu⟩ := examples_gap (2^n)
  have hx := hu b _ (h _ _ f)
  have hv := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (example_height hn hr) p)
  exact he.not_ge (hx.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 2) 3)) 2))

end LogRank.Literals
