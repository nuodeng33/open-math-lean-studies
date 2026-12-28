import SlopeFace

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn
variable (g : OrderFn K) {a b n i j : ℕ} {x y : K} {f h : K⟦X⟧}

theorem price_bound (f : K⟦X⟧) (a b : ℕ) (h : ∀ j, g.poles f j * b ≤ a*j) :
    g.bound a b f 0 := by
  intro i he
  have h₁ := (g.floor _ he)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg b)
  have h₃ : ((g.pole (coeff i f):ℕ):ℤ)*b ≤ (a:ℤ)*i := by exact_mod_cast h i
  rw [height]
  linarith

theorem positive_never_largest (hf : g.Root f) (hz : g.poles f 0 = 0)
    (i : ℕ) (hi : 0 < g.poles f i) :
    ∃ m, g.poles f i * m < g.poles f m * i := by
  by_contra! h
  let a := g.poles f i
  have hp : 0 < i := Nat.pos_of_ne_zero (fun e => by rw [e,hz] at hi;omega)
  have hc := g.price_bound f a i h
  obtain ⟨he,ht⟩ := g.active (x := coeff i f) hi
  have hit : g.height a i i (coeff i f) = 0 := by
    rw [height,ht]
    change (a:ℤ)*i + (i:ℤ) * -(a:ℤ) = 0
    ring
  have hex : ∃ j, coeff j f ≠ 0 ∧ g.height a i j (coeff j f) = 0 := ⟨i,he,hit⟩
  obtain ⟨ha,hb⟩ := Nat.find_spec hex
  apply g.no_face hf hi hp (i := Nat.find hex)
  refine ⟨hc,ha,hb,?_⟩
  intro j hj hn
  exact lt_of_le_of_ne (hc j hn) (fun heq => Nat.find_min hex hj ⟨hn,heq.symm⟩)

def regular : Subring K⟦X⟧ where
  carrier := {f | ∀ n, g.ge 0 (coeff n f)}
  add_mem' := by
    intro f h hf hh n
    rw [map_add]
    exact g.plus (hf n) (hh n)
  neg_mem' := by
    intro f hf n
    rw [map_neg]
    exact g.minus (hf n)
  mul_mem' := by
    intro f h hf hh n
    rw [coeff_mul]
    apply g.ge_sum
    exact fun p _ => g.times (hf p.1) (hh p.2)
  zero_mem' := by
    intro n
    rw [map_zero]
    exact g.ge_zero 0
  one_mem' := by
    intro n
    by_cases h : n = 0
    · subst n
      simp [coeff_one,ge,g.one]
    simp [coeff_one,h,ge]

theorem constant_mem {f : K⟦X⟧} (hf : f ∈ g.regular) (n : ℕ) :
    g.ge 0 (coeff n f) := hf n

end OrderFn

def euler : Derivation K K⟦X⟧ K⟦X⟧ :=
  (PowerSeries.X : K⟦X⟧) • (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧)

theorem euler_coeff (f : K⟦X⟧) (n : ℕ) :
    coeff n (euler f) = (n:K) * coeff n f := by
  change coeff n (PowerSeries.X * derivative f) = _
  cases n with
  | zero => simp
  | succ n =>
    have h := PowerSeries.coeff_X_pow_mul (derivative f) 1 n
    rw [pow_one] at h
    rw [h,coeff_derivative,Nat.cast_succ,mul_comm]

theorem iter_coeff (f : K⟦X⟧) (n j : ℕ) :
    coeff n (euler^[j] f) = (n:K)^j * coeff n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',euler_coeff,ih,pow_succ',mul_assoc]

theorem OrderFn.regular_euler (g : OrderFn K) {f : K⟦X⟧} (hf : f ∈ g.regular) :
    euler f ∈ g.regular := by
  intro i
  rw [euler_coeff]
  exact g.times (g.const i) (hf i)

end PoleSequence
end
