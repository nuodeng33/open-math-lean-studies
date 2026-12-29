import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

abbrev Phase := AddCircle (1:ℚ)
def half : Phase := ((1/2:ℚ) : Phase)

structure Chain (x : ℕ → G) : Prop where
  first : (2:ℕ) • x 0 = 0
  step : ∀ i, (2:ℕ) • x (i+1) = x i

theorem unwind {x : ℕ → G} (hx : Chain x) (n : ℕ) :
    (2:ℕ)^n • x n = x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_smul,hx.step,ih]

theorem killed {x : ℕ → G} (hx : Chain x) (n : ℕ) :
    (2:ℕ)^(n+1) • x n = 0 := by
  rw [pow_succ',mul_smul,unwind hx,hx.first]

theorem exactOrder {x : ℕ → G} (hx : Chain x) (h : x 0 ≠ 0) (n : ℕ) :
    addOrderOf (x n) = 2^(n+1) :=
  addOrderOf_eq_prime_pow (by rwa [unwind hx]) (killed hx n)

theorem shift {x : ℕ → G} (hx : Chain x) (n d : ℕ) :
    (2:ℤ)^d • x (n+d) = x n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,mul_smul,show (2:ℤ) • x (n+(d+1)) = x (n+d) by
      simpa only [two_smul, Nat.add_assoc] using hx.step (n+d),ih]

theorem signal {x : ℕ → G} (hx : Chain x) (f : G →+ H) :
    Chain (fun n => f (x n)) :=
  ⟨by rw [←map_nsmul,hx.first,map_zero],
    fun i => by rw [←map_nsmul,hx.step]⟩

theorem doubleHalf : (2:ℕ) • half = 0 := by
  unfold half
  rw [←AddCircle.coe_nsmul,two_smul,add_halves,AddCircle.coe_period]

theorem half_ne : half ≠ 0 := by
  intro e
  obtain ⟨z,h⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ)).mp e
  rw [zsmul_eq_mul,mul_one] at h
  have h0 : (0:ℚ) < z := by linarith
  have h1 : (z:ℚ) < 1 := by linarith
  have h2 : 0 < z := by exact_mod_cast h0
  have h3 : z < 1 := by exact_mod_cast h1
  omega

theorem onlyHalf (p : Phase) (h : (2:ℕ) • p = 0) : p = 0 ∨ p = half := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective p
  change (2:ℕ) • (x : Phase) = 0 at h
  rw [←AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff, two_smul] at h
  obtain ⟨z,hz⟩ := h
  rw [zsmul_eq_mul,mul_one] at hz
  rcases Int.even_or_odd z with ⟨a,rfl⟩|⟨a,rfl⟩
  · left
    apply (AddCircle.coe_eq_zero_iff (1:ℚ)).mpr
    refine ⟨a,?_⟩
    rw [zsmul_eq_mul,mul_one]
    push_cast at hz
    linarith
  · right
    apply sub_eq_zero.mp
    change (x:Phase) - ((1/2:ℚ):Phase) = 0
    rw [←AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    refine ⟨a,?_⟩
    rw [zsmul_eq_mul,mul_one]
    push_cast at hz
    linarith

end Dyad
