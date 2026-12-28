import SlopeWeight

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn
variable (g : OrderFn K) {a b n i j : ℕ} {x y : K} {f h : K⟦X⟧}

theorem before (hf : g.Face a b f i) (hh : g.Face a b h j)
    {x y : ℕ} (he : x < i ∨ y < j) (hp : x+y = n)
    (hz : coeff x f*coeff y h ≠ 0) :
    1 ≤ g.height a b n (coeff x f*coeff y h) := by
  rw [g.weight_mul a b hp hz]
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
  rcases he with h₁|h₂
  · have := hf.first _ h₁ hx
    have := hh.ok _ hy
    omega
  have := hh.first _ h₂ hy
  have := hf.ok _ hx
  omega

theorem multiply (hf : g.Face a b f i) (hh : g.Face a b h j) :
    g.Face a b (f*h) (i+j) := by
  let term := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 h
  let o := g.ord (term (i,j))
  have ht : term (i,j) ≠ 0 := mul_ne_zero hf.term hh.term
  have hw : g.height a b (i+j) (term (i,j)) = 0 := by
    change g.height a b (i+j) (coeff i f * coeff j h) = 0
    rw [g.weight_mul a b (rfl : i+j=i+j) ht,hf.hit,hh.hit,zero_add]
  have he (p : ℕ × ℕ) (hp : p ∈ antidiagonal (i+j)) (hn : p ≠ (i,j)) :
      g.ge (o+1) (term p) := by
    intro hz
    have hsum := mem_antidiagonal.mp hp
    apply g.higher (a := a) (b := b) (i := i+j)
    rw [hw]
    apply g.before hf hh (by
      by_contra! ha
      exact hn (Prod.ext (by omega) (by omega))) hsum hz
  obtain ⟨hma,hmb⟩ := g.unique_min (s := antidiagonal (i+j)) (f := term)
    (j := (i,j)) (mem_antidiagonal.mpr rfl) ht (a := o) rfl he
  refine ⟨g.mul_bound hf.ok hh.ok,?_,?_,?_⟩
  · rw [coeff_mul]; exact hma
  · rw [coeff_mul]
    change g.height a b (i+j) (∑ p ∈ antidiagonal (i+j),term p) = 0
    rw [height,hmb]
    exact hw
  intro n hn
  rw [coeff_mul]
  intro hh'
  have ht' := g.weight_sum (antidiagonal n) term (a := a) (b := b) (n := n)
    (B := 1) (by
      intro p hp hz
      have hx := mem_antidiagonal.mp hp
      exact g.before hf hh (by omega) hx hz) hh'
  exact ht'

theorem power_face (hf : g.Face a b f i) (k : ℕ) : g.Face a b (f^k) (k*i) := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul]
    exact ⟨g.bound_one _ _,by simp,by simp [height,g.one],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact g.multiply ih hf

/-- A monic equation with all the other coefficients vanishing
at the closed point. -/
def Root (f : K⟦X⟧) : Prop :=
  ∃ (m : ℕ) (A : ℕ → K⟦X⟧), 0 < m ∧
    (∀ i < m, (∀ n, g.ge 0 (coeff n (A i))) ∧ g.ge 1 (coeff 0 (A i))) ∧
    f^m = ∑ i ∈ range m, A i * f^i

theorem no_face (hf : g.Root f) (ha : 0 < a) (hb : 0 < b) (he : g.Face a b f i) :
    False := by
  obtain ⟨m,A,_,hr,hs⟩ := hf
  have hl : g.bound a b (f^m) 1 := by
    rw [hs]
    apply g.sum_bound
    intro j hj
    obtain ⟨h0,h1⟩ := hr j (mem_range.mp hj)
    have hand : g.bound a b (A j) 1 := by
      intro n hn
      rw [height]
      rcases n.eq_zero_or_pos with h|h
      · subst n
        have ht := mul_pos (Int.natCast_pos.mpr hb) (show 0 < g.ord _ from h1 hn)
        simp only [Nat.cast_zero,mul_zero,zero_add]
        exact ht
      have ht := mul_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr h)
      have hu := mul_nonneg (Int.natCast_nonneg b) (h0 n hn)
      omega
    exact g.mul_bound hand (g.power_bound he.ok j)
  have hx := g.power_face he m
  have h := hl _ hx.term
  rw [hx.hit] at h
  omega

end OrderFn

end PoleSequence
end
