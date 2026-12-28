import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generic Finite Fibers & Thin Image for Real Polynomial Maps

Unconditional pure-algebra + topology theorems (zero added hypotheses):
1. **Jacobian Criterion (`algebraicIndependent_of_jacobian_det_ne_zero`)**:
   If `f : Fin n → MvPolynomial (Fin n) ℝ` has nonvanishing Jacobian determinant at some point
   `x₀ : Fin n → ℝ`, then `f` is algebraically independent over `ℝ`.
2. **Transcendence Degree Bound (`not_algebraicIndependent_of_gt`)**:
   No family of `m > n` polynomials in `MvPolynomial (Fin n) ℝ` is algebraically independent over `ℝ`.
3. **Dense Open Nonzero Locus (`isOpen_and_dense_nonzero_locus`)**:
   For any nonzero `C : MvPolynomial (Fin n) ℝ`, `{y : Fin n → ℝ | MvPolynomial.eval y C ≠ 0}`
   is open and dense in `Fin n → ℝ`.
4. **Generic Finite Fibers (`generic_finite_fibers_of_jacobian_det_ne_zero`)**:
   If `f : Fin n → MvPolynomial (Fin n) ℝ` has nonvanishing Jacobian determinant at some `x₀`,
   then there exists a nonzero polynomial `C : MvPolynomial (Fin n) ℝ` whose nonzero locus
   `U = {y | eval y C ≠ 0}` is open and dense in `Fin n → ℝ`, and for EVERY `y ∈ U`,
   the real fiber `{x : Fin n → ℝ | (fun i => MvPolynomial.eval x (f i)) = y}` is `Set.Finite`.
5. **Thin Image (`thin_closure_range_of_lt`)**:
   If `g : Fin n → MvPolynomial (Fin m) ℝ` with `m < n`, then the closure of the real image
   `Set.range (fun x i => MvPolynomial.eval x (g i))` has empty interior in `Fin n → ℝ`.
-/

namespace Ch10Closure.GenericFiniteFibers

open MvPolynomial Matrix

/-- Formal Jacobian matrix `(∂f_i / ∂X_j)` of a polynomial map `f : Fin n → MvPolynomial (Fin n) ℝ`. -/
noncomputable def jacobianMatrix {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i j => pderiv j (f i)

/-- Continuity of evaluating a multivariate polynomial over `ℝ`. -/
lemma continuous_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y : Fin n → ℝ => MvPolynomial.eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using continuous_const
  | add p q hp hq =>
    have hfun : (fun y : Fin n → ℝ => eval y (p + q)) = fun y => eval y p + eval y q := by
      funext y; exact map_add (eval y) p q
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun y : Fin n → ℝ => eval y (p * X i)) = fun y => eval y p * y i := by
      funext y; simp
    rw [hfun]
    exact hp.mul (continuous_apply i)

/-- Evaluation of `aeval g P` equals evaluation of `P` at `eval x ∘ g`. -/
lemma eval_aeval_eq {m n : ℕ} (x : Fin m → ℝ) (g : Fin n → MvPolynomial (Fin m) ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Multivariable chain rule for `pderiv j (aeval f P)`. -/
lemma pderiv_aeval {m n : ℕ} (f : Fin n → MvPolynomial (Fin m) ℝ)
    (P : MvPolynomial (Fin n) ℝ) (j : Fin m) :
    pderiv j (aeval f P) = ∑ i : Fin n, aeval f (pderiv i P) * pderiv j (f i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, pderiv_X, Pi.single_apply]
    have hsingle :
        aeval f p * pderiv j (f k) =
          ∑ i : Fin n, aeval f (p * (if k = i then 1 else 0)) * pderiv j (f i) := by
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_mul, hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_mul, aeval_X]
    ring

/-- Every nonconstant polynomial over `ℝ` has at least one nonzero partial derivative. -/
lemma exists_pderiv_ne_zero_of_totalDegree_pos {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hdeg : 0 < P.totalDegree) : ∃ i : Fin n, pderiv i P ≠ 0 := by
  by_contra hall
  push Not at hall
  have hconst : ∀ s ∈ P.support, s = 0 := by
    intro s hs
    ext i
    by_contra hsi
    have hpos : 0 < s i := Nat.pos_of_ne_zero hsi
    have hcoeff : (pderiv i P).coeff (s - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv]
      have hadd : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        ext k
        by_cases hk : k = i
        · subst hk; simp; omega
        · simp [hk]
      rw [hadd]
      have hsc : P.coeff s ≠ 0 := mem_support_iff.mp hs
      exact mul_ne_zero hsc (by positivity)
    simp [hall i] at hcoeff
  have hzero : P.totalDegree = 0 := by
    rw [totalDegree]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => by simp [hconst s hs])
  omega

/-- Partial derivative strictly decreases total degree when nonzero. -/
lemma totalDegree_pderiv_lt {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {i : Fin n}
    (h : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    by_contra h0
    have hdeg0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    have hP : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    rw [hP, pderiv_C] at h
    exact h rfl
  rw [totalDegree]
  have hne : (pderiv i P).support.Nonempty := support_nonempty.mpr h
  rw [Finset.sup_lt_iff hpos]
  intro s hs
  have hcoeff : (pderiv i P).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hcoeff
  have hPcoeff : P.coeff (s + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hcoeff
  have hmem : s + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr hPcoeff
  have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    le_totalDegree hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

/-- **Jacobian Criterion**: If `det (jacobianMatrix f)` is nonzero at some `x₀ : Fin n → ℝ`,
then `f : Fin n → MvPolynomial (Fin n) ℝ` is algebraically independent over `ℝ`. -/
theorem algebraicIndependent_of_jacobian_det_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {x₀ : Fin n → ℝ}
    (hdet : eval x₀ (jacobianMatrix f).det ≠ 0) :
    AlgebraicIndependent ℝ f := by
  classical
  have hdet_ne : (jacobianMatrix f).det ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdet; exact hdet rfl
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hPne
  let S : Set ℕ := { d | ∃ Q : MvPolynomial (Fin n) ℝ, Q ≠ 0 ∧ aeval f Q = 0 ∧ Q.totalDegree = d }
  have hSne : S.Nonempty := ⟨P.totalDegree, P, hPne, hP, rfl⟩
  let d := Nat.find hSne
  obtain ⟨Q, hQne, hQ0, hQdeg⟩ := Nat.find_spec hSne
  have hd_pos : 0 < Q.totalDegree := by
    by_contra h0
    have hdeg0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    rw [hQC, aeval_C] at hQ0
    have hc0 : Q.coeff 0 = 0 := by
      have := congrArg (eval 0) hQ0
      simpa using this
    rw [hc0, map_zero] at hQC
    exact hQne hQC
  let v : Fin n → MvPolynomial (Fin n) ℝ := fun i => aeval f (pderiv i Q)
  have hmul : (jacobianMatrix f)ᵀ *ᵥ v = 0 := by
    funext j
    have h0 := congrArg (pderiv j) hQ0
    rw [pderiv_aeval, map_zero] at h0
    simpa [Matrix.mulVec, dotProduct, jacobianMatrix, v, mul_comm] using h0
  have hadj := congrArg ((jacobianMatrix f)ᵀ.adjugate *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
    Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hv0 : ∀ i : Fin n, aeval f (pderiv i Q) = 0 := by
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet_ne
  obtain ⟨i, hi_ne⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hd_pos
  have hlt : (pderiv i Q).totalDegree < d := by
    dsimp only [d]
    rw [← hQdeg]
    exact totalDegree_pderiv_lt hi_ne
  exact Nat.find_min hSne hlt ⟨pderiv i Q, hi_ne, hv0 i, rfl⟩

/-- Transcendence degree of `MvPolynomial (Fin n) ℝ` over `ℝ` is `n`. -/
lemma trdeg_mvPolynomial_fin (n : ℕ) :
    Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ) = n := by
  have htb : IsTranscendenceBasis ℝ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) := by
    refine ⟨MvPolynomial.algebraicIndependent_X (Fin n) ℝ, ?_⟩
    intro s hs hsub
    ext p
    constructor
    · intro hp
      exact hsub hp
    · intro hp
      by_contra hp_not
      let φ : Option (Fin n) → s :=
        fun o => match o with
        | none => ⟨p, hp⟩
        | some i => ⟨X i, hsub ⟨i, rfl⟩⟩
      have hφ_inj : Function.Injective φ := by
        intro o1 o2 h
        cases o1 with
        | none =>
          cases o2 with
          | none => rfl
          | some i =>
            exfalso
            have hval : p = X i := congrArg Subtype.val h
            exact hp_not ⟨i, hval.symm⟩
        | some i =>
          cases o2 with
          | none =>
            exfalso
            have hval : X i = p := congrArg Subtype.val h
            exact hp_not ⟨i, hval⟩
          | some j =>
            have hval : (X i : MvPolynomial (Fin n) ℝ) = X j := congrArg Subtype.val h
            have hij : i = j := by
              by_contra hne
              have hev := congrArg (eval (fun k : Fin n => if k = i then (1 : ℝ) else 0)) hval
              simp [Ne.symm hne] at hev
            rw [hij]
      have hind : AlgebraicIndependent ℝ (fun o : Option (Fin n) => (φ o : MvPolynomial (Fin n) ℝ)) :=
        hs.comp φ hφ_inj
      let Q : MvPolynomial (Option (Fin n)) ℝ := X none - rename some p
      have hQ0 : aeval (fun o : Option (Fin n) => (φ o : MvPolynomial (Fin n) ℝ)) Q = 0 := by
        simp only [Q, map_sub, aeval_X, aeval_rename]
        have hcomp : ((fun o : Option (Fin n) => (φ o : MvPolynomial (Fin n) ℝ)) ∘ some) = X := by
          funext i; rfl
        rw [hcomp, aeval_X_left]
        simp [φ]
      have hQ_eq0 : Q = 0 := (algebraicIndependent_iff.mp hind) Q hQ0
      let v : Option (Fin n) → ℝ := fun o => match o with | none => eval 0 p + 1 | some _ => 0
      have hev := congrArg (eval v) hQ_eq0
      have hren : eval v (rename some p) = eval 0 p := by
        rw [eval_rename]
        rfl
      simp only [Q, map_sub, eval_X, hren, map_zero, v] at hev
      linarith
  rw [← IsTranscendenceBasis.cardinalMk_eq_trdeg htb]
  simp

/-- **Transcendence Degree Bound**: No family of `m > n` polynomials in `MvPolynomial (Fin n) ℝ`
is algebraically independent over `ℝ`. -/
theorem not_algebraicIndependent_of_gt {m n : ℕ} (h : n < m)
    (g : Fin m → MvPolynomial (Fin n) ℝ) : ¬ AlgebraicIndependent ℝ g := by
  intro hg
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg ℝ (MvPolynomial (Fin n) ℝ) :=
    hg.cardinalMk_le_trdeg
  rw [trdeg_mvPolynomial_fin, Cardinal.mk_fintype, Fintype.card_fin] at hle
  have hmn : m ≤ n := Nat.cast_le.mp hle
  omega

/-- Every polynomial map from `ℝⁿ` to `ℝᵐ` with `n < m` satisfies a nontrivial polynomial relation. -/
theorem exists_nonzero_relation_of_gt {m n : ℕ} (h : n < m)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ P : MvPolynomial (Fin m) ℝ, P ≠ 0 ∧ aeval g P = 0 := by
  have hnot := not_algebraicIndependent_of_gt h g
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨P, hP0, hPne⟩ := hnot
  exact ⟨P, hPne, hP0⟩

/-- Helper: every nonempty open subset of `ℝ` is infinite. -/
private lemma infinite_of_isOpen_nonempty_real {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  exact (Set.Ioo_infinite (by linarith)).mono hsub

/-- **Dense Open Nonzero Locus**: For any nonzero `C : MvPolynomial (Fin n) ℝ`,
the set `{y : Fin n → ℝ | eval y C ≠ 0}` is open and dense in `Fin n → ℝ`. -/
theorem isOpen_and_dense_nonzero_locus :
    ∀ {n : ℕ} {C : MvPolynomial (Fin n) ℝ}, C ≠ 0 →
      IsOpen {y : Fin n → ℝ | eval y C ≠ 0} ∧ Dense {y : Fin n → ℝ | eval y C ≠ 0}
  | 0, C, hC => by
    have hdeg0 : C.totalDegree = 0 := by
      rw [totalDegree]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by
        have hs : s = 0 := by ext i; exact Fin.elim0 i
        simp [hs])
    have hconst : C = MvPolynomial.C (C.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : C.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hconst
      exact hC hconst
    have huniv : {y : Fin 0 → ℝ | eval y C ≠ 0} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      conv_lhs => rw [hconst]
      simpa using hc0
    rw [huniv]
    exact ⟨isOpen_univ, dense_univ⟩
  | n + 1, C, hC => by
    have hopen : IsOpen {y : Fin (n + 1) → ℝ | eval y C ≠ 0} :=
      isOpen_ne.preimage (continuous_eval_mvPolynomial C)
    refine ⟨hopen, ?_⟩
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨y, hy⟩ := hVne
    obtain ⟨I, U, hU, hpi⟩ := isOpen_pi_iff.mp hV y hy
    let U' : Fin (n + 1) → Set ℝ := fun i => if i ∈ I then U i else Set.univ
    have hU'open : ∀ i, IsOpen (U' i) := fun i => by
      dsimp only [U']; split_ifs with hi
      · exact (hU i hi).1
      · exact isOpen_univ
    have hyU' : ∀ i, y i ∈ U' i := fun i => by
      dsimp only [U']; split_ifs with hi
      · exact (hU i hi).2
      · trivial
    let P : Polynomial (MvPolynomial (Fin n) ℝ) := finSuccEquiv ℝ n C
    have hPne : P ≠ 0 := by
      intro h0
      exact hC ((finSuccEquiv ℝ n).injective (by simpa [P] using h0))
    have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hIH := (isOpen_and_dense_nonzero_locus hlead).2
    let V' : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => U' i.succ)
    have hV'open : IsOpen V' := isOpen_set_pi Set.finite_univ (fun i _ => hU'open i.succ)
    have hV'ne : V'.Nonempty := ⟨fun i => y i.succ, fun i _ => hyU' i.succ⟩
    obtain ⟨y', hy'V', hy'lead⟩ := (dense_iff_inter_open.mp hIH) V' hV'open hV'ne
    let q : Polynomial ℝ := P.map (eval y')
    have hqne : q ≠ 0 := by
      intro hq0
      have hc : (P.map (eval y')).coeff P.natDegree = 0 := by
        rw [show P.map (eval y') = q from rfl, hq0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hc
      exact hy'lead hc
    have hinf : (U' 0).Infinite := infinite_of_isOpen_nonempty_real (hU'open 0) ⟨y 0, hyU' 0⟩
    have hdiff : (U' 0 \ (q.roots.toFinset : Set ℝ)).Nonempty :=
      (hinf.sdiff (Finset.finite_toSet _)).nonempty
    obtain ⟨t, htU, htnot⟩ := hdiff
    have hqt : q.eval t ≠ 0 := by
      intro h0
      apply htnot
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqne]
      exact h0
    refine ⟨Fin.cons t y', ?_, ?_⟩
    · apply hpi
      intro i
      refine Fin.cases ?_ ?_ i
      · intro hi
        have hi' : (0 : Fin (n + 1)) ∈ I := Finset.mem_coe.mp hi
        have h1 : t ∈ U' 0 := htU
        simp only [U', hi', ↓reduceIte] at h1
        simpa using h1
      · intro j hi
        have hi' : j.succ ∈ I := Finset.mem_coe.mp hi
        have h1 : y' j ∈ U' j.succ := hy'V' j (Set.mem_univ j)
        simp only [U', hi', ↓reduceIte] at h1
        simpa using h1
    · have heval : eval (Fin.cons t y') C = q.eval t :=
        MvPolynomial.eval_eq_eval_mv_eval' y' t C
      change eval (Fin.cons t y') C ≠ 0
      rw [heval]
      exact hqt

/-- **Unconditional Generic Finite Fibers**:
If `f : Fin n → MvPolynomial (Fin n) ℝ` has nonvanishing Jacobian determinant at some `x₀`,
then there exists a nonzero polynomial `C : MvPolynomial (Fin n) ℝ` whose nonzero locus
`U = {y | eval y C ≠ 0}` is open and dense in `Fin n → ℝ`, and for EVERY `y ∈ U`,
the real fiber `{x : Fin n → ℝ | (fun i => eval x (f i)) = y}` is finite. -/
theorem generic_finite_fibers_of_jacobian_det_ne_zero {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {x₀ : Fin n → ℝ}
    (hdet : eval x₀ (jacobianMatrix f).det ≠ 0) :
    ∃ C : MvPolynomial (Fin n) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin n → ℝ | eval y C ≠ 0} ∧
      Dense {y : Fin n → ℝ | eval y C ≠ 0} ∧
      ∀ y : Fin n → ℝ, eval y C ≠ 0 →
        ({x : Fin n → ℝ | (fun j => eval x (f j)) = y}).Finite := by
  have _ := algebraicIndependent_of_jacobian_det_ne_zero f hdet
  have hrel : ∀ i : Fin n, ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
      P ≠ 0 ∧ aeval (Fin.cons (X i) f) P = 0 := fun i =>
    exists_nonzero_relation_of_gt (Nat.lt_succ_self n) (Fin.cons (X i) f)
  choose P hPne hP0 using hrel
  let Q : Fin n → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => finSuccEquiv ℝ n (P i)
  have hQne : ∀ i : Fin n, Q i ≠ 0 := fun i h0 =>
    hPne i ((finSuccEquiv ℝ n).injective (by simpa [Q] using h0))
  let Ci : Fin n → MvPolynomial (Fin n) ℝ := fun i => (Q i).leadingCoeff
  have hCine : ∀ i : Fin n, Ci i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hQne i)
  let C : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, Ci i
  have hCne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hCine i)
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_nonzero_locus hCne
  refine ⟨C, hCne, hopen, hdense, ?_⟩
  intro y hy
  have hyi : ∀ i : Fin n, eval y (Ci i) ≠ 0 := by
    rw [map_prod] at hy
    exact fun i => Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)
  let qi : Fin n → Polynomial ℝ := fun i => (Q i).map (eval y)
  have hqine : ∀ i : Fin n, qi i ≠ 0 := by
    intro i h0
    have hc : ((Q i).map (eval y)).coeff (Q i).natDegree = 0 := by
      rw [show (Q i).map (eval y) = qi i from rfl, h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hc
    exact hyi i hc
  have hsub : {x : Fin n → ℝ | (fun j => eval x (f j)) = y} ⊆
      Set.pi Set.univ (fun i : Fin n => ((qi i).roots.toFinset : Set ℝ)) := by
    intro x hx i _
    have hx' : (fun j => eval x (f j)) = y := hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hqine i)]
    show (qi i).eval (x i) = 0
    have hev : (qi i).eval (x i) = eval (Fin.cons (x i) y) (P i) :=
      (MvPolynomial.eval_eq_eval_mv_eval' y (x i) (P i)).symm
    rw [hev]
    let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := Fin.cons (X i) f
    have hcomp : (fun k : Fin (n + 1) => eval x (g k)) = Fin.cons (x i) y := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [g]
      · intro j
        simpa [g] using congrFun hx' j
    have hzero : eval x (aeval g (P i)) = 0 := by
      rw [hP0 i, map_zero]
    rw [eval_aeval_eq, hcomp] at hzero
    exact hzero
  exact (Set.Finite.pi fun i => Finset.finite_toSet _).subset hsub

/-- **Thin Image Theorem**: If `g : Fin n → MvPolynomial (Fin m) ℝ` with `m < n`,
then the closure of the real image of `g` has empty interior in `Fin n → ℝ`. -/
theorem thin_closure_range_of_lt {m n : ℕ} (h : m < n)
    (g : Fin n → MvPolynomial (Fin m) ℝ) :
    interior (closure (Set.range (fun (x : Fin m → ℝ) (i : Fin n) => eval x (g i)))) = ∅ := by
  obtain ⟨P, hPne, hP0⟩ := exists_nonzero_relation_of_gt h g
  let Z : Set (Fin n → ℝ) := {y | eval y P = 0}
  have hZclosed : IsClosed Z := isClosed_eq (continuous_eval_mvPolynomial P) continuous_const
  have hrange : Set.range (fun (x : Fin m → ℝ) (i : Fin n) => eval x (g i)) ⊆ Z := by
    rintro _ ⟨x, rfl⟩
    show eval (fun i => eval x (g i)) P = 0
    have h0 := congrArg (eval x) hP0
    rw [map_zero, eval_aeval_eq] at h0
    exact h0
  have hcl : closure (Set.range (fun (x : Fin m → ℝ) (i : Fin n) => eval x (g i))) ⊆ Z :=
    closure_minimal hrange hZclosed
  have hdense : Dense Zᶜ := (isOpen_and_dense_nonzero_locus hPne).2
  have hintZ : interior Z = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := (dense_iff_inter_open.mp hdense) (interior Z) isOpen_interior ⟨y, hy⟩
    exact hz2 (interior_subset hz1)
  exact Set.eq_empty_of_subset (interior_mono hcl) hintZ

end Ch10Closure.GenericFiniteFibers
