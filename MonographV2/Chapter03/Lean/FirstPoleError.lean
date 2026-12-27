import FirstPoleColumns

/-! The constant and linear columns have integral even coefficients.
Their odd coefficients, including the free P₁₁, obey a common bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) (u : Γ)

theorem bounded_parts (T V W L P O : K[X]) (t d r h : K)
    (hg : (parityGrade v u).Good T) (hv : (parityGrade v u).Good V)
    (hw : (parityGrade v u).Good W) (hl : (parityGrade v u).Good L)
    (hp : (parityGrade v u).Good P) (ho : (parityGrade v u).Good O)
    (hu : u ≤ 1) (ht : v t ≤ 1) (hd : v d ≤ 1) (hr : v r ≤ u) (hh : v h ≤ 1) :
    let g := parityGrade v u
    g.Good (constantPart T V W L P O t d r) ∧ g.Good (linearPart T V W L P t d r h) := by
  let g := parityGrade v u
  have even {z : K} (a : v z ≤ 1) : g.pure 0 z := ⟨a, fun h => False.elim (by omega)⟩
  have ht0 : g.pure 0 t := even ht
  have he : g.pure 11 (P.coeff 11) := hp 11
  have hr1 : g.pure 1 r := ⟨hr.trans hu,fun _ => hr⟩
  have htwo : g.pure 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact g.add g.one g.one
  have h2 : g.Good 2 := by
    simpa only [map_ofNat] using g.constant htwo
  have htx : g.Good (C (2*t)) := g.constant (g.mul htwo ht0)
  have hsq : g.Good (C (t^2)) := by
    rw [pow_two]
    exact g.constant (g.mul ht0 ht0)
  have hX : g.Good (X^2) := by
    have j : g.pure 2 1 := ⟨(map_one v).le,fun z => False.elim (by omega)⟩
    simpa using g.mono j
  have hH : g.Good (axis h) := g.good_add hX (g.constant (even hh))
  have heX : g.Good (C (P.coeff 11)*X) := by
    have j : g.pure 1 (P.coeff 11) := ⟨(hp 11).1,fun _ => (hp 11).2 (by decide)⟩
    simpa only [pow_one] using g.mono j
  have hB : g.Good (offset d r) :=
    g.good_add (by simpa only [pow_one] using g.mono hr1) (g.constant (even hd))
  have hA := g.good_add (g.good_mul (g.constant ht0) hw) hB
  have hK := g.good_add (g.good_mul hsq hw) (g.good_mul htx hB)
  have jc : g.pure 0 (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11) := by
    have a : g.pure 0 (P.coeff 8) := g.period (by decide) (hp 8)
    have b : g.pure 0 (V.coeff 5*P.coeff 11) := g.period (by decide) (g.mul (hv 5) he)
    have c : g.pure 0 (r*P.coeff 11) := g.period (by decide) (g.mul hr1 he)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.neg (g.mul ht0 (g.add a (g.neg b)))) (g.neg c)
  have j3 : g.pure 3 (-(t*P.coeff 11)) :=
    g.period (by decide) (g.neg (g.mul ht0 he))
  have hJ := g.good_add (g.mono j3) (g.constant jc)
  constructor
  · exact g.good_sub (g.good_add (g.good_sub (g.good_sub ho (g.good_mul hA hp))
      (g.good_mul hK (g.good_add hA hl))) (g.good_mul (g.good_mul hB hB) hv))
      (g.good_mul (g.good_add hg hA) hJ)
  · exact g.good_sub (g.good_add (g.good_sub (g.good_sub (g.good_sub
      (g.good_mul (g.good_mul (g.good_mul h2 hH) hB) hv) (g.good_mul hH hp))
      (g.good_mul hK hH)) (g.good_mul (g.good_mul htx hH) (g.good_add hA hl)))
      (g.good_mul (g.good_add hg hA) heX)) (g.good_mul hH hJ)

theorem bounded_cut (V Z : K[X]) (i : ℕ)
    (hv : (parityGrade v u).Good V) (hz : (parityGrade v u).Good Z) :
    (parityGrade v u).pure i (cut V i Z) := by
  let g := parityGrade v u
  have even : g.pure 0 (Z.coeff 8) := g.period (by decide) (hz 8)
  have h := g.mul even (hv i)
  rw [Nat.zero_add] at h
  rw [cut,sub_eq_add_neg]
  exact g.add (hz i) (g.neg h)

theorem bound_column (s a b x : K) (i : ℕ)
    (ha : (parityGrade v u).pure i a) (hb : (parityGrade v u).pure i b)
    (hs : 1 < v s) (eq : 0=a+s*b+s^2*x) :
    (parityGrade v u).pure i (s*x) := by
  have bound {z : Γ} (ha : v a ≤ z) (hb : v b ≤ z) : v (s*x) ≤ z := by
    have he : s*(s*x)= -(a+s*b) := by linear_combination -eq
    have ht : v (s*(s*x)) ≤ v s*z := by
      rw [he,Valuation.map_neg]
      apply v.map_add_le
      · exact ha.trans (le_mul_of_one_le_left zero_le hs.le)
      · rw [map_mul]
        exact mul_le_mul_of_nonneg_left hb zero_le
    rw [map_mul] at ht
    exact le_of_mul_le_mul_left ht (zero_lt_one.trans hs)
  exact ⟨bound ha.1 hb.1, fun h => bound (ha.2 h) (hb.2 h)⟩

#print axioms bounded_parts
#print axioms bounded_cut
#print axioms bound_column
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
