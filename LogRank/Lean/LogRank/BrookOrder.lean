module

public import LogRank.BrookBilinear

/-! Products raise the order in the fixed nilpotent ideal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


omit [Fintype I] in
def Deep (P : Ideal R) (n : ℕ) (x : I → R) : Prop := ∀ i, x i ∈ P^n

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.lower (h : Deep P n x) (hm : m ≤ n) : Deep P m x :=
  fun i => Ideal.pow_le_pow_right hm (h i)

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.none (P : Ideal R) (x : I → R) : Deep P 0 x :=
  fun i => by simp

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.zero (P : Ideal R) (n : ℕ) : Deep P n (0 : I → R) :=
  fun _ => Ideal.zero_mem _

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.vanish (h : Deep P n x) (hd : P^(d+1) = ⊥) (hn : d < n) : x = 0 := by
  funext i
  have hv := h.lower hn i
  rw [hd] at hv
  exact Ideal.mem_bot.mp hv

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.add (ha : Deep P n x) (hb : Deep P n y) : Deep P n (x+y) :=
  fun i => Ideal.add_mem _ (ha i) (hb i)

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.sub (ha : Deep P n x) (hb : Deep P n y) : Deep P n (x-y) :=
  fun i => (P^n).sub_mem (ha i) (hb i)

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.neg (ha : Deep P n x) : Deep P n (-x) :=
  fun i => (P^n).neg_mem (ha i)

omit [Fintype I] in
theorem Deep.scale (ha : Deep P n x) (c : ℝ) : Deep P n (c • x) := by
  intro i
  rw [Pi.smul_apply,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (ha i)

omit [Fintype I] [Fintype J] [Algebra ℝ R] in
theorem Deep.sum {F : J → I → R} {u : Finset J} (h : ∀ j ∈ u, Deep P n (F j)) :
    Deep P n (∑ j ∈ u, F j) := by
  intro i
  rw [Finset.sum_apply]
  exact (P^n).sum_mem fun j hj => h j hj i

theorem Deep.fused (hx : Deep P m x) (hy : Deep P n y) (M : Matrix I (I × I) ℝ) :
    Deep P (m+n) (fuse M x y) := by
  intro i
  unfold fuse
  refine (P^(m+n)).sum_mem fun j _ => (P^(m+n)).sum_mem fun k _ => ?_
  rw [Algebra.smul_def,pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hx j) (hy k))

end LogRank.Square.Fast.Brook
