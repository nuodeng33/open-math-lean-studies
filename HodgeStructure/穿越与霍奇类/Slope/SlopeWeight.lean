import SlopeOrder

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn
variable (g : OrderFn K) {a b n i j : ℕ} {x y : K} {f h : K⟦X⟧}

def height (a b n : ℕ) (x : K) : ℤ := (a:ℤ)*n + (b:ℤ)*g.ord x

def bound (a b : ℕ) (f : K⟦X⟧) (B : ℤ) : Prop :=
  ∀ n, coeff n f ≠ 0 → B ≤ g.height a b n (coeff n f)

structure Face (a b : ℕ) (f : K⟦X⟧) (n : ℕ) : Prop where
  ok : g.bound a b f 0
  term : coeff n f ≠ 0
  hit : g.height a b n (coeff n f) = 0
  first : ∀ i < n, coeff i f ≠ 0 → 0 < g.height a b i (coeff i f)

theorem monotone_height {i : ℕ} (h : g.ord x ≤ g.ord y) :
    g.height a b i x ≤ g.height a b i y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b))

theorem higher {i : ℕ} (h : g.height a b i x < g.height a b i y) :
    g.ord x + 1 ≤ g.ord y := by
  have hx : g.ord x < g.ord y :=
    lt_of_not_ge fun hz => h.not_ge (g.monotone_height hz)
  omega

theorem weight_sum {ι : Type*} (s : Finset ι) (u : ι → K) {B : ℤ}
    (h : ∀ i ∈ s, u i ≠ 0 → B ≤ g.height a b n (u i))
    (he : (∑ i ∈ s, u i) ≠ 0) : B ≤ g.height a b n (∑ i ∈ s, u i) := by
  by_contra! hu
  have he' : g.ge (g.ord (∑ i ∈ s, u i)+1) (∑ i ∈ s, u i) := by
    refine g.ge_sum fun i hi hn => ?_
    have ha : g.ord (∑ i ∈ s, u i) < g.ord (u i) :=
      lt_of_not_ge fun hn' => hu.not_ge ((h i hi hn).trans (g.monotone_height hn'))
    omega
  have := he' he
  omega

theorem weight_mul (a b : ℕ) (hn : i+j = n) (he : x*y ≠ 0) :
    g.height a b n (x*y) = g.height a b i x + g.height a b j y := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp he
  unfold height
  rw [g.mul hx hy,← hn,Nat.cast_add]
  ring

theorem mul_bound {A B : ℤ} (hf : g.bound a b f A) (hh : g.bound a b h B) :
    g.bound a b (f*h) (A+B) := by
  intro n
  rw [coeff_mul]
  apply g.weight_sum
  intro p hp he
  rw [g.weight_mul a b (mem_antidiagonal.mp hp) he]
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  exact add_le_add (hf _ h₁) (hh _ h₂)

theorem bound_one (a b : ℕ) : g.bound a b 1 0 := by
  intro j hj
  rcases j.eq_zero_or_pos with e|e
  · simp [e,height,g.one]
  · simp [coeff_one,e.ne'] at hj

theorem power_bound (hf : g.bound a b f 0) (k : ℕ) : g.bound a b (f^k) 0 := by
  induction k with
  | zero => rw [pow_zero]; exact g.bound_one _ _
  | succ k ih =>
    rw [pow_succ]
    exact g.mul_bound ih hf

theorem sum_bound {ι : Type*} (s : Finset ι) (p : ι → K⟦X⟧) {A : ℤ}
    (h : ∀ i ∈ s, g.bound a b (p i) A) : g.bound a b (∑ i ∈ s, p i) A := by
  intro n
  rw [map_sum]
  exact g.weight_sum _ _ (fun i hi => h i hi n)

end OrderFn

end PoleSequence
end
