module

public import O45StatementCore
public import MAISParametricPolynomials
public import MAISParametricSignature
public import MAISHermiteQuery

@[expose] public section

/-!
# Eliminating one real variable with symbolic coefficients

Every coefficient is an expression in the remaining parameters. All
specialization-dependent arithmetic choices are compiled as branches
on the signs of rational-coefficient parameter polynomials.
-/

open Polynomial SignType
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricSignature
open MAIS.PolynomialSigns MAIS.HermiteQuery
open MAIS.RealSignature MAIS.SymmetricElimination
open scoped Polynomial

namespace MAIS.ParametricElimination

noncomputable section


private theorem specialize_chooseFactor {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    specialize x ((chooseFactor p).run x) =
      if (specialize x p).natDegree ≠ 0 then specialize x p else 1 := by
  have h := leading_correct x p
  simp only [chooseFactor, SignTree.run_bind]
  cases he : (leading p).run x with
  | none =>
    rw [he] at h
    simp [h]
  | some pair =>
    obtain ⟨n, a⟩ := pair
    rw [he] at h
    have hd : (specialize x p).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    simp only [SignTree.run_leaf, hd]
    split_ifs <;> simp


private theorem specialize_cuttingTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((cuttingTree p).run x) = cuttingPolynomial (fun i => specialize x (p i)) := by
  induction n with
  | zero => simp [cuttingTree, cuttingPolynomial]
  | succ n ih =>
    simp only [cuttingTree, SignTree.run_bind, SignTree.run_leaf, specialize_mul,
      specialize_chooseFactor, ih, cuttingPolynomial, Finset.prod_filter, Fin.prod_univ_succ]


private theorem specialize_rawTestTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((rawTestTree p).run x) = rawTestPolynomial (fun i => specialize x (p i)) := by
  let r := (cuttingTree p).run x
  let d := ParametricPolynomials.derivative r
  have hr : specialize x r = cuttingPolynomial (fun i => specialize x (p i)) :=
    specialize_cuttingTree x p
  have h := leading_correct x d
  have hd : specialize x d = (cuttingPolynomial (fun i => specialize x (p i))).derivative :=
    (specialize_derivative x r).trans (congrArg Polynomial.derivative hr)
  simp only [rawTestTree, SignTree.run_bind]
  change specialize x (SignTree.run x (match (leading d).run x with
    | none => .leaf r | some _ => .leaf (mul r d))) = _
  unfold rawTestPolynomial
  dsimp only
  cases he : (leading d).run x with
  | none =>
    rw [he] at h
    have hz := hd.symm.trans h
    simp [hz, hr]
  | some pair =>
    obtain ⟨m, b⟩ := pair
    rw [he] at h
    have hn : specialize x d ≠ 0 := by
      intro hz
      simp [hz] at h
    simp [hr, hd, hd ▸ hn]


private theorem specialize_testTree {ι : Type*} {n : ℕ} (x : ι → ℝ)
    (p : Fin n → Coefficients ι) :
    specialize x ((testTree p).run x) = testPolynomial (fun i => specialize x (p i)) := by
  simp only [testTree, SignTree.run_bind, makeMonic_correct, (divMod_correct x _ _).1,
    gcd_correct, specialize_derivative, specialize_rawTestTree, testPolynomial_eq_euclidean]


private theorem eval_sumExprs {ι : Type*} {n : ℕ} (x : ι → ℝ) (f : Fin n → Expr ι) :
    (sumExprs f).eval x = ∑ i, (f i).eval x := by
  induction n with
  | zero => simp [sumExprs]
  | succ n ih => simp only [sumExprs, Expr.eval_add, Fin.sum_univ_succ, ih]


private theorem eval_remainderCoeffTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι) (k : ℕ) :
    ((remainderCoeffTree q g k).run x).eval x = (specialize x g % specialize x q).coeff k := by
  rw [remainderCoeffTree, SignTree.run_bind, SignTree.run_leaf, ← coeff_specialize,
    (divMod_correct x _ _).2]


private theorem run_matrixTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι)
    (hq : (specialize x q).Monic) :
    ((matrixTree q g (specialize x q).natDegree).run x).map (Expr.eval x) =
      hermiteMatrix (specialize x q) (specialize x g) := by
  ext i j
  unfold matrixTree
  rw [Matrix.map_apply]
  change Expr.eval x ((SignTree.sequenceFin (fun i : Fin (specialize x q).natDegree =>
    SignTree.sequenceFin (fun j : Fin (specialize x q).natDegree =>
      (SignTree.sequenceFin fun k : Fin (specialize x q).natDegree =>
        remainderCoeffTree q (mul g (ParametricPolynomials.monomial (i.val + j.val + k.val) 1)) k.val).bind
        (fun terms => .leaf (sumExprs terms))))).run x i j) = _
  rw [SignTree.run_sequenceFin]
  dsimp only
  rw [SignTree.run_sequenceFin]
  dsimp only
  simp only [SignTree.run_bind, SignTree.run_leaf,
    SignTree.run_sequenceFin, eval_sumExprs, eval_remainderCoeffTree, specialize_mul, specialize_monomial,
    Expr.eval_one, monomial_one_right_eq_X_pow, hermiteMatrix, modByMonic_eq_mod _ hq]


private theorem run_queryTree {ι : Type*} (x : ι → ℝ) (q g : Coefficients ι)
    (hq : (specialize x q).Monic) :
    (queryTree q g).run x = matrixSignature (hermiteMatrix (specialize x q) (specialize x g)) := by
  have h := leading_correct x q
  simp only [queryTree, SignTree.run_bind]
  cases he : (leading q).run x with
  | none =>
    rw [he] at h
    exact (hq.ne_zero h).elim
  | some pair =>
    obtain ⟨n, c⟩ := pair
    rw [he] at h
    have hn : (specialize x q).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    subst n
    rw [SignTree.run_bind, run_compileSignature, run_matrixTree x q g hq]


private theorem eval_powExpr {ι : Type*} (x : ι → ℝ) (a : Expr ι) (n : ℕ) :
    (powExpr a n).eval x = a.eval x ^ n := by
  induction n with
  | zero => simp [powExpr]
  | succ n ih => simp only [powExpr, Expr.eval_mul, pow_succ', ih]


private theorem run_endSignTree {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) (r : Bool) :
    (endSignTree p r).run x = sign ((specialize x p).leadingCoeff *
      (if r then 1 else -1) ^ (specialize x p).natDegree) := by
  have h := leading_correct x p
  simp only [endSignTree, SignTree.run_bind]
  cases he : (leading p).run x with
  | none =>
    rw [he] at h
    simp [h]
  | some pair =>
    obtain ⟨n, c⟩ := pair
    rw [he] at h
    have hn : (specialize x p).natDegree = n := natDegree_eq_of_degree_eq_some h.1
    cases r <;> simp [Expr.run_signTree, eval_powExpr, hn, h.2]


private theorem specialize_powPoly {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) (n : ℕ) :
    specialize x (powPoly p n) = specialize x p ^ n := by
  induction n with
  | zero => simp [powPoly]
  | succ n ih => simp only [powPoly, specialize_mul, pow_succ', ih]


private theorem specialize_prodPoly {ι : Type*} {n : ℕ} (x : ι → ℝ) (p : Fin n → Coefficients ι) :
    specialize x (prodPoly p) = ∏ i, specialize x (p i) := by
  induction n with
  | zero => simp [prodPoly]
  | succ n ih => simp only [prodPoly, specialize_mul, Fin.prod_univ_succ, ih]


/-- The output of symbolic elimination agrees with real existence at
every parameter assignment, including degree drops and zero inputs. -/
theorem compileExists_correct {ι : Type*} {n : ℕ} (p : Fin n → Coefficients ι)
    (accepts : (Fin n → SignType) → Bool) (x : ι → ℝ) :
    ((compileExists p accepts).run x = true) ↔
      ∃ t : ℝ, accepts (signs (fun i => specialize x (p i)) t) := by
  have hq : (specialize x ((testTree p).run x)).Monic := by
    rw [specialize_testTree]
    exact testPolynomial_monic _
  let q := testPolynomial (fun i => specialize x (p i))
  let g (powers : Fin n → Fin 3) := ∏ i, specialize x (p i) ^ (powers i).val
  have hsig (powers : Fin n → Fin 3) :
      HasSignature (weightedTrace (AdjoinRoot.mk q (g powers)))
        (matrixSignature (hermiteMatrix q (g powers))) := by
    apply hasSignature_of_isometry (hermiteMatrix_isometry (testPolynomial_monic _) _)
    apply hasSignature_matrixSignature
    apply Matrix.IsSymm.ext
    intro i j
    simp only [hermiteMatrix, add_comm j.val i.val]
  unfold compileExists
  simp only [SignTree.run_bind, SignTree.run_sequenceFin, run_endSignTree,
    SignTree.run_sequenceFinite, run_queryTree _ _ _ hq, specialize_prodPoly, specialize_powPoly,
    SignTree.run_leaf, decide_eq_true_eq]
  rw [exists_satisfying_iff_hermite (fun i => specialize x (p i)) (fun s => accepts s = true) _ hsig]
  simp only [g, q]
  rw [specialize_testTree x p]
  rfl

end

#print axioms MAIS.ParametricElimination.compileExists_correct

end MAIS.ParametricElimination
