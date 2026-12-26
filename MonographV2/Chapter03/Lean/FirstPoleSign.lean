import FirstPoleSymbols
import SecondFiniteGradedHigh
import BRowScheme

/-! The signs of the eleven original entries and P₁₁. These are computed
before passing to the residue field and before any root is chosen. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

variable {K : Type} [CommRing K]

lemma sign_mod (i : ℕ) : (-1 : K)^i = (-1 : K)^(i%2) := by
  have h := congrArg (fun n : ℕ => (-1 : K)^n) (Nat.mod_add_div i 2)
  change (-1:K)^(i%2+2*(i/2)) = (-1:K)^i at h
  rw [pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one] at h
  exact h.symm

def signGrade (σ : K ≃+* K) : Grade K where
  pure i x := σ x = (-1 : K)^i*x
  zero i := by rw [map_zero,mul_zero]
  one := by rw [map_one,pow_zero,one_mul]
  add {i x y} hx hy := by rw [map_add,hx,hy,mul_add]
  neg {i x} hx := by rw [map_neg,hx,mul_neg]
  mul {i j x y} hx hy := by rw [map_mul,hx,hy,pow_add]; ring
  period {i j x} h hx := by
    rw [hx,sign_mod i,sign_mod j,show i%2=j%2 by omega]

theorem aligned_physical :
    Aligned (signGrade (fractionSign P31)) (physical src₁) := by
  intro j
  change fractionSign P31 (trueNormalized j * trueParam^(color j%2)) =
    (-1 : PencilSource)^(color j) * (trueNormalized j * trueParam^(color j%2))
  rw [map_mul,trueNormalized_sign,map_pow,trueParam_sign,sign_mod (color j)]
  rcases Nat.mod_two_eq_zero_or_one (color j) with h|h
  · rw [h,pow_zero,pow_zero,pow_zero,one_mul]
  rw [h,pow_one,pow_one,pow_one,mul_neg,neg_one_mul]

theorem rational_fixed (q : ℚ) :
    (signGrade (fractionSign P31)).pure 0 (algebraMap ℚ PencilSource q) := by
  change fractionSign P31 (algebraMap ℚ PencilSource q) = (-1 : PencilSource)^0 * _
  rw [pow_zero,one_mul]
  exact DFunLike.congr_fun (Subsingleton.elim
    ((fractionSign P31).toRingHom.comp (algebraMap ℚ PencilSource))
    (algebraMap ℚ PencilSource)) q

variable [Nontrivial K] [Algebra ℚ K]
theorem section_grade (g : Grade K) (hq : ∀ q : ℚ,g.pure 0 (algebraMap ℚ K q))
    (z : AffineB.Labels K) (hal : Aligned g z) :
    let w := origInput z
    g.pure 0 w.c ∧ g.pure 2 w.s ∧ g.pure 1 w.r ∧
    g.Good (sectionT (AffineB.F z) w) := by
  let w := origInput z
  have hd := good_twelfth g hal
  have hy := good_F g hal
  obtain ⟨hv,hp,hw,_⟩ := finite_high_graded_div g
    (AffineB.F_top z) (AffineB.twelfth_top z) hy hd
  have ht : g.pure 0 w.t := g.period (i:=4) (by decide) (hd 4)
  have hc : g.pure 0 w.c := by
    change g.pure 0 ((AffineB.twelfth z).coeff 0 - w.t * (origW z).coeff 0)
    rw [sub_eq_add_neg]
    exact g.add (hd 0) (g.neg (g.mul ht (hw 0)))
  have hs : g.pure 2 w.s :=
    g.period (i:=0+10) (by decide) (g.mul (hq (1/2)) (g.neg (hp 10)))
  have hr : g.pure 1 w.r := by
    have h : g.pure 9 ((origV z).coeff 6*(origP z).coeff 11) :=
      g.period (i:=6+11) (by decide) (g.mul (hv 6) (hp 11))
    change g.pure 1 (half ((origV z).coeff 6*(origP z).coeff 11 - (origP z).coeff 9))
    rw [sub_eq_add_neg]
    exact g.period (i:=0+9) (by decide) (g.mul (hq (1/2)) (g.add h (g.neg (hp 9))))
  have hr' : g.Good (C w.r * X) := by simpa only [pow_one] using g.mono hr
  refine ⟨hc,hs,hr,?_⟩
  rw [(originalT_agree z).1]
  exact g.good_sub (g.good_sub hd (g.good_mul (g.constant ht) hw))
    (g.good_add (g.good_add (g.mono hs) hr') (g.constant hc))

theorem signal (g : Grade K) (hq : ∀ q : ℚ,g.pure 0 (algebraMap ℚ K q))
    (z : AffineB.Labels K) (hal : Aligned g z) :
    let w := origInput z
    g.pure 10 w.a ∧ g.pure 9 w.b ∧ g.pure 8 w.d ∧
    g.pure 6 w.f ∧ g.pure 5 w.g ∧ g.pure 0 w.x ∧ g.pure 4 w.t ∧
    g.pure 0 w.c ∧ g.pure 2 w.s ∧ g.pure 1 w.r ∧
    g.pure 11 ((pOf (AffineB.F z) (sectionT (AffineB.F z) w)).coeff 11) := by
  have hd := good_twelfth g hal
  have hy := good_F g hal
  have hl := (finite_high_graded_div g
    (AffineB.F_top z) (AffineB.twelfth_top z) hy hd).2.2.2
  obtain ⟨hc,hs,hr,ht⟩ := section_grade g hq z hal
  have hp := (finite_high_graded_div g
    (AffineB.F_top z) (section_center _ _) hy ht).2.1
  exact ⟨hd 10,hd 9,hd 8,hl 6,hl 5,hal 5,hd 4,hc,hs,hr,hp 11⟩

#print axioms aligned_physical
#print axioms rational_fixed
#print axioms section_grade
#print axioms signal
end
end MultiplicationBudget.BReflection.GeometricMass
