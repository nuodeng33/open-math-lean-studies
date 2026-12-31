import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-! A two-orbit argument over rational coefficients.
No action is required on the vector space of values. -/

namespace Collision.Orbit
open scoped Classical
variable {G A B W : Type*} [Group G] [Fintype G] [MulAction G A]
  [MulAction G B] [AddCommGroup W]

noncomputable def block (G : Type*) [Group G] [Fintype G] [MulAction G A]
    [MulAction G B] (j : A) (f : B → W) (x : B) : W :=
  ∑ g : MulAction.stabilizer G j, f ((g:G) • x)

theorem block_eq (j : A) (f : B → W) (x y : B)
    (h : ∃ g : G, g • j = j ∧ g • x = y) :
    block G j f x = block G j f y := by
  obtain ⟨g,hg,rfl⟩ := h
  let d : MulAction.stabilizer G j := ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩
  symm
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ ?_
  intro i
  change f ((i:G) • g • x) = f (((i:G) * g) • x)
  rw [mul_smul]

theorem fixed_block (G : Type*) [Group G] [Fintype G] [MulAction G A]
    (j : A) (D : A → W) :
    block G j D j = Fintype.card (MulAction.stabilizer G j) • D j := by
  unfold block
  have h : ∀ g : MulAction.stabilizer G j, (g:G) • j = j :=
    fun g => MulAction.mem_stabilizer_iff.mp g.property
  simp only [h, Finset.sum_const, Finset.card_univ]

theorem block_total (G : Type*) [Group G] [Fintype G] [MulAction G A]
    [Fintype A] (j : A) (D : A → W) :
    ∑ i, block G j D i = Fintype.card (MulAction.stabilizer G j) • ∑ i, D i := by
  unfold block
  rw [Finset.sum_comm]
  have h (g : MulAction.stabilizer G j) :
      ∑ i, D ((g:G) • i) = ∑ i, D i :=
    Equiv.sum_comp (MulAction.toPerm (g:G)) D
  simp only [h, Finset.sum_const, Finset.card_univ]

variable [Module ℚ W]
theorem nat_cancel {n : ℕ} (hn : n ≠ 0) {x y : W} (h : n • x = n • y) : x = y := by
  apply smul_right_injective W (Nat.cast_ne_zero (R := ℚ) |>.mpr hn)
  simpa only [Nat.cast_smul_eq_nsmul] using h

theorem block_detects (G : Type*) [Group G] [Fintype G] [MulAction G A]
    [Fintype A] (D : A → W) (hd : ∃ x y, D x ≠ D y) :
    ∃ j l, block G j D j ≠ block G j D l := by
  by_contra hn
  have h (j l : A) : block G j D l = block G j D j := by
    exact Eq.symm (by_contradiction fun h' => hn ⟨j,l,h'⟩)
  have t (j : A) : Fintype.card A • D j = ∑ i, D i := by
    apply nat_cancel (n := Fintype.card (MulAction.stabilizer G j))
      Fintype.card_pos.ne'
    rw [← block_total G j D, smul_comm, ← fixed_block G j D]
    calc
      _ = ∑ _i : A, block G j D j := by rw [Finset.sum_const, Finset.card_univ]
      _ = _ := Finset.sum_congr rfl (fun i _ => (h j i).symm)
  obtain ⟨x,y,hxy⟩ := hd
  have : Nonempty A := ⟨x⟩
  exact hxy (nat_cancel Fintype.card_pos.ne' ((t x).trans (t y).symm))

variable [Fintype A] [Fintype B]

theorem block_relation (D : A → W) (E : B → W) (a : A → ℚ) (b : B → ℚ)
    (rel : ∀ g : G, (∑ i, a i • D (g • i)) + (∑ i, b i • E (g • i)) = 0)
    (j : A) (r : G) :
    (∑ i, a i • block G j D (r • i)) + (∑ i, b i • block G j E (r • i)) = 0 := by
  unfold block
  simp only [Finset.smul_sum]
  conv_lhs =>
    lhs
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun g _ => by simpa only [mul_smul] using rel ((g:G)*r)

theorem tagged_sum (a : A → ℚ) (i : A) (X Y : W) :
    ∑ k, a k • (if k = i then X else Y) =
       (∑ k, a k) • Y + a i • (X-Y) := by
  have e (k : A) : a k • (if k = i then X else Y) =
      a k • Y + (if k = i then a k • (X-Y) else 0) := by
    by_cases h : k = i
    · rw [ite_eq_left h, ite_eq_left h, smul_sub, add_sub_cancel]
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_smul]

/-- Double transitivity on A and transitivity on A × B suffice.
The second orbit may be replaced by a zero-valued singleton. -/
theorem coefficients (D : A → W) (E : B → W) (a : A → ℚ) (b : B → ℚ)
    (trans : ∀ x y : A, ∃ g : G, g • x = y)
    (two : ∀ j x y : A, x ≠ j → y ≠ j → ∃ g : G, g • j = j ∧ g • x = y)
    (cross : ∀ j : A, ∀ x y : B, ∃ g : G, g • j = j ∧ g • x = y)
    (hd : ∃ x y, D x ≠ D y)
    (rel : ∀ g : G, (∑ i, a i • D (g • i)) + (∑ i, b i • E (g • i)) = 0) :
    ∀ x y, a x = a y := by
  obtain ⟨j,l,hjl⟩ := block_detects G D hd
  have hlj : l ≠ j := by intro h; exact hjl (congrArg (block G j D) h.symm)
  let X := block G j D j
  let Y := block G j D l
  let Z := ∑ k, b k • block G j E k
  have t (i : A) : ((∑ k, a k) • Y + a i • (X-Y)) + Z = 0 := by
    obtain ⟨r,hr⟩ := trans i j
    have e (k : A) : block G j D (r • k) = if k = i then X else Y := by
      by_cases hk : k = i
      · rw [ite_eq_left hk,hk,hr]
      rw [ite_eq_right hk]
      have hkj : r • k ≠ j := fun h => hk
        ((MulAction.toPerm r).injective (h.trans hr.symm))
      exact block_eq j D (r • k) l (two j _ _ hkj hlj)
    have f (k : B) : block G j E (r • k) = block G j E k :=
      block_eq j E (r • k) k (cross j _ _)
    simpa only [e,f,tagged_sum,Z] using block_relation D E a b rel j r
  intro x y
  apply smul_left_injective ℚ (sub_ne_zero.mpr hjl)
  exact add_left_cancel (add_right_cancel ((t x).trans (t y).symm))

end Collision.Orbit
