module

public import SignBudget.OneRoot

@[expose] public section

/-!
# Strict rational witnesses for the finite estimate

Strict comparison in the finite selection leaves room to perturb all
weights to rational numbers. This does not assume the budgeted infimum
is attained, or put an a priori height bound on the rational weights.
-/

set_option autoImplicit false
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Pencil

theorem infVal_lt_locate {r : ℕ} {F : Form r} (hr : 0 < r)
    (hF : ∀ z, 0 ≤ MvPolynomial.eval z F) (hu : 0 < infVal F) :
    infVal F < locate F := by
  let S := acceptedStrict (Fintype.card (Box F)) (fun _ => crest (pencil F))
    (accept (pencil F) (startVec F))
  have hn : S.Nonempty := by
    by_contra h
    have hpos := hu.trans_le (locate_bounds hr hF hu).1
    rw [locate,selectedStrict,dite_eq_right h] at hpos
    exact lt_irrefl _ hpos
  have hmem : locate F ∈ S := by
    rw [locate,selectedStrict,dite_eq_left hn]
    exact Finset.min'_mem _ _
  exact (test_iff hr hF _).mp (Finset.mem_filter.mp hmem).2.2

/-- Any strict upper level of the score contains rational weights. -/
theorem rational_below {r : ℕ} {F : Form r} {u : ℝ} (hu : infVal F < u) :
    ∃ q : Fin r → ℚ, MvPolynomial.eval (fun i => (q i : ℝ)) F < u := by
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hu
  have hd : DenseRange (fun q : Fin r → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X := fun _ : Fin r => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) fun _ => Rat.denseRange_cast
  exact hd.exists_mem_open (isOpen_lt F.continuous_eval continuous_const) ⟨z,hz⟩

end Pencil
namespace MF01

open Pencil Pencil.Compiler

/-- All rows, including the two operands of every gate and the final
readout, are filled with the given rational weights. -/
def rationalProgram (m : ℕ) (q : Fin (width m) → ℚ) : Poly :=
  readout Polynomial.X (weights (slots m (fun i => (q i : ℝ)))) m

theorem rationalProgram_feasible (m : ℕ) (q : Fin (width m) → ℚ) :
    Feasible m (rationalProgram m q) := readout_feasible _ _

/-- The moment condition alone certifies a candidate on both full intervals. -/
theorem rationalProgram_lt {m p : ℕ} {δ U : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (hp : 0 < p) (hU : 0 ≤ U) (q : Fin (width m) → ℚ)
    (hq : MvPolynomial.eval (fun i => (q i : ℝ)) (score m p δ) < U ^ (2*p)) :
    worst (rationalProgram m q) δ < U := by
  obtain ⟨ε,he,hpow⟩ := fits_of_moment (2^m) p h1 hp (rationalProgram_feasible m q).bound
  rw [score_eval] at hq
  exact (worst_le hd h1 he).trans_lt (lt_of_pow_lt_pow_left₀ _ hU (hpow.trans_lt hq))

/-- The strict score certificate exists at every positive integer precision. -/
theorem rational_score_witness (m p : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (hp : 0 < p) :
    ∃ q : Fin (width m) → ℚ, MvPolynomial.eval (fun i => (q i : ℝ)) (score m p δ) <
      (scaleAt m p δ) ^ (2*p) := by
  have hr : 0 < width m := by unfold width; positivity
  have he := positive_error m hd h1
  have hF : 0 < infVal (score m p δ) :=
    (pow_pos he _).trans_le (score_lower m p hd h1 hp)
  have hu := infVal_lt_locate hr (score_nonneg m p δ) hF
  rw [scaleAt,Real.rpow_inv_natCast_pow (hF.trans hu).le (by positivity)]
  exact rational_below hu

/-- A rational circuit beats the upper estimate strictly, for every real gap. -/
theorem oneRoot_rational_witness (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    ∃ q : Fin (width m) → ℚ, Feasible m (rationalProgram m q) ∧
      worst (rationalProgram m q) δ < oneRoot m δ := by
  obtain ⟨q,hq⟩ := rational_score_witness m (2^m) hd h1 (by positivity)
  refine ⟨q,rationalProgram_feasible m q,
    rationalProgram_lt hd h1 (p := 2^m) (by positivity) (oneRoot_bounds m hd h1).1.le q ?_⟩
  rw [oneRoot_eq m hd h1,A_eq]
  exact hq

theorem oneRoot_witness (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    ∃ P, Feasible m P ∧ worst P δ < oneRoot m δ := by
  obtain ⟨q,hq,hw⟩ := oneRoot_rational_witness m hd h1
  exact ⟨_,hq,hw⟩

theorem oneRoot_strict (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    optimal m δ < oneRoot m δ := by
  obtain ⟨P,hP,hw⟩ := oneRoot_witness m hd h1
  rw [optimal_eq m hd h1]
  exact (E_le hP (worst_fits P hd h1)).trans_lt hw

/-- The unreduced moment count yields a slightly sharper factor. -/
theorem oneRoot_tight (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    oneRoot m δ ≤ ((16:ℝ)*4^m+4)^((1:ℝ)/2^(m+1)) * optimal m δ := by
  rw [oneRoot_eq m hd h1,A_eq,optimal_eq m hd h1]
  have h : ratioAt m (2^m) = ((16:ℝ)*4^m+4)^((1:ℝ)/2^(m+1)) := by
    unfold ratioAt count
    push_cast
    rw [one_div,pow_succ 2 m, mul_comm ((2:ℝ)^m) 2]
    rw [show (4:ℝ)^m = 2^m*2^m by rw [←mul_pow]; norm_num]
    congr 1
    ring
  rw [←h]
  exact (precision m (2^m) hd h1 (by positivity)).2

open RationalTest

/-- Test a rational program by integer powers and one strict comparison.
The polynomial is formed over the rationals before substituting the gap. -/
def witnessTest (m : ℕ) (δ : ℝ) (q : Fin (width m) → ℚ) : Bool :=
  let F := MvPolynomial.map (Center.atGap δ) (rationalScore m (2^m))
  let v := winner F
  decide ((MvPolynomial.eval (fun i => (q i : ℝ)) F) ^ power v < raw v)

theorem witnessTest_iff (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (q : Fin (width m) → ℚ) :
    witnessTest m δ q = true ↔
    MvPolynomial.eval (fun i => (q i : ℝ)) (score m (2^m) δ) <
      oneRoot m δ ^ (2*2^m : ℕ) := by
  have hr : 0 < width m := by unfold width; positivity
  have hF : 0 < infVal (score m (2^m) δ) :=
    (pow_pos (positive_error m hd h1) _).trans_le
      (score_lower m _ hd h1 (by positivity))
  obtain ⟨hv,_⟩ := winner_spec hr (score_nonneg m (2^m) δ) hF
  simp only [witnessTest,rationalScore_eq,decide_eq_true_eq]
  rw [← pow_lt_pow_iff_left₀ (score_nonneg m _ δ _) (pow_nonneg
    (oneRoot_bounds m hd h1).1.le _) hv.1.ne', ← pow_mul, Nat.mul_comm (2*2^m)]
  rw [oneRoot,rationalScore_eq,root,Real.rpow_inv_natCast_pow hv.2.le
    (Nat.mul_ne_zero hv.1.ne' (by positivity))]

theorem witnessTest_exists (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    ∃ q : Fin (width m) → ℚ, witnessTest m δ q = true := by
  obtain ⟨q,hq⟩ := rational_score_witness m (2^m) hd h1 (by positivity)
  refine ⟨q,(witnessTest_iff m hd h1 q).mpr ?_⟩
  rw [oneRoot_eq m hd h1,A_eq]
  exact hq

theorem witnessTest_sound (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1)
    (q : Fin (width m) → ℚ) (hq : witnessTest m δ q = true) :
    Feasible m (rationalProgram m q) ∧ worst (rationalProgram m q) δ < oneRoot m δ :=
  ⟨rationalProgram_feasible m q,
    rationalProgram_lt hd h1 (p := 2^m) (by positivity) (oneRoot_bounds m hd h1).1.le q
      ((witnessTest_iff m hd h1 q).mp hq)⟩

end MF01
end SignBudget
