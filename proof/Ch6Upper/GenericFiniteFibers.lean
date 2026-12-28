module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas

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

@[expose] public section

namespace Ch6Upper.GenericFiniteFibers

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
    rw [hall i] at hcoeff; simp at hcoeff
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


/-- Elementary Cauchy-style root bound for any univariate real polynomial `q` at degree `d`
when `q.natDegree ≤ d` and `q.coeff d ≠ 0`: every root `t` satisfies
`|t| ≤ 1 + (∑ k ∈ Finset.range d, |q.coeff k|) / |q.coeff d|`. -/
theorem root_abs_le_one_add_sum_div {q : Polynomial ℝ} {d : ℕ}
    (hdeg : q.natDegree ≤ d) (hlead : q.coeff d ≠ 0) {t : ℝ} (hroot : q.eval t = 0) :
    |t| ≤ 1 + (∑ k ∈ Finset.range d, |q.coeff k|) / |q.coeff d| := by
  have hpos : 0 ≤ (∑ k ∈ Finset.range d, |q.coeff k|) / |q.coeff d| :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  by_cases ht1 : |t| ≤ 1
  · linarith
  push Not at ht1
  have hsum_eval : q.eval t = ∑ k ∈ Finset.range (d + 1), q.coeff k * t ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [Finset.sum_range_succ] at hsum_eval
  have hlead_eq : q.coeff d * t ^ d = - ∑ k ∈ Finset.range d, q.coeff k * t ^ k := by
    linarith [hroot, hsum_eval]
  cases d with
  | zero =>
    simp at hlead_eq
    exact (hlead hlead_eq).elim
  | succ m =>
    have habs := congrArg abs hlead_eq
    rw [abs_mul, abs_pow, abs_neg] at habs
    have hpow_split : |t| ^ (m + 1) = |t| * |t| ^ m := by rw [pow_succ']
    have hbound_rhs : |∑ k ∈ Finset.range (m + 1), q.coeff k * t ^ k| ≤
        (∑ k ∈ Finset.range (m + 1), |q.coeff k|) * |t| ^ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul, abs_pow]
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hpow_le : |t| ^ k ≤ |t| ^ m :=
        pow_le_pow_right₀ ht1.le hkm
      exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    rw [hpow_split, ← mul_assoc] at habs
    have hle : |q.coeff (m + 1)| * |t| * |t| ^ m ≤
        (∑ k ∈ Finset.range (m + 1), |q.coeff k|) * |t| ^ m := by
      linarith [habs, hbound_rhs]
    have htm_pos : 0 < |t| ^ m := pow_pos (by linarith) m
    have hle2 : |q.coeff (m + 1)| * |t| ≤ ∑ k ∈ Finset.range (m + 1), |q.coeff k| :=
      le_of_mul_le_mul_right hle htm_pos
    have hdiv : |t| ≤ (∑ k ∈ Finset.range (m + 1), |q.coeff k|) / |q.coeff (m + 1)| := by
      rwa [le_div_iff₀ (abs_pos.mpr hlead), mul_comm]
    linarith

/-- Strip trailing powers of `T` from a nonzero polynomial `R ∈ A[T]` over a domain `A`
to produce `R' ∈ A[T]` with `R'.coeff 0 ≠ 0` and `R = X ^ k * R'`. -/
lemma strip_X_pow_domain {A : Type*} [CommRing A] [IsDomain A] :
    ∀ (m : ℕ) (R : Polynomial A), R.natDegree ≤ m → R ≠ 0 →
      ∃ (k : ℕ) (R' : Polynomial A), R = Polynomial.X ^ k * R' ∧ R'.coeff 0 ≠ 0
  | 0, R, hdeg, hne => by
    refine ⟨0, R, by simp, ?_⟩
    have hC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    intro h0
    rw [h0, map_zero] at hC
    exact hne hC
  | m + 1, R, hdeg, hne => by
    by_cases hc0 : R.coeff 0 ≠ 0
    · exact ⟨0, R, by simp, hc0⟩
    push Not at hc0
    let R1 := R.divX
    have hdecomp : R = Polynomial.X * R1 := by
      have h1 := Polynomial.X_mul_divX_add R
      rw [hc0, map_zero, add_zero] at h1
      exact h1.symm
    have hR1ne : R1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdecomp
      exact hne hdecomp
    have hRpos : 0 < R.natDegree := by
      by_contra hle
      have hC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hle))
      rw [hc0, map_zero] at hC
      exact hne hC
    have hR1deg : R1.natDegree ≤ m := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨k, R', hR1eq, hR'0⟩ := strip_X_pow_domain m R1 hR1deg hR1ne
    refine ⟨k + 1, R', ?_, hR'0⟩
    rw [hdecomp, hR1eq, pow_succ', mul_assoc]

/-- Reversed univariate polynomial `∑_{j=0}^d R.coeff (d - j) X^j`, turning `R.coeff 0`
into the degree-`d` coefficient and mapping nonzero roots `u` of `R` to roots `u⁻¹`. -/
noncomputable def revPoly {n : ℕ} (R : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∑ j ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff (R.natDegree - j)) * Polynomial.X ^ j

lemma revPoly_natDegree_le {n : ℕ} (R : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (revPoly R).natDegree ≤ R.natDegree := by
  unfold revPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro j hj
  have hj' : j ≤ R.natDegree := by have := Finset.mem_range.mp hj; omega
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hj'

lemma poly_eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

lemma poly_coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

lemma continuousAt_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {g : ι → X → ℝ} {x : X} (hg : ∀ i ∈ s, ContinuousAt (g i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (0 : ℝ)) x)
  | @insert a s ha ih =>
    have h1 : ContinuousAt (g a) x := hg a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun y => ∑ i ∈ s, g i y) x :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 : ContinuousAt (fun y => g a y + ∑ i ∈ s, g i y) x := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

lemma revPoly_coeff_top {n : ℕ} (R : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (revPoly R).coeff R.natDegree = R.coeff 0 := by
  unfold revPoly
  rw [poly_coeff_finset_sum, Finset.sum_eq_single R.natDegree]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

lemma revPoly_eval_inv_eq_zero {n : ℕ} (R : Polynomial (MvPolynomial (Fin n) ℝ))
    (y : Fin n → ℝ) {u : ℝ} (hu : u ≠ 0) (h0 : (R.map (eval y)).eval u = 0) :
    ((revPoly R).map (eval y)).eval u⁻¹ = 0 := by
  let d := R.natDegree
  have hexp : (R.map (eval y)).eval u =
      ∑ k ∈ Finset.range (d + 1), eval y (R.coeff k) * u ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans le_rfl))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map]
  have hrev : ((revPoly R).map (eval y)).eval u⁻¹ =
      (u⁻¹) ^ d * ∑ k ∈ Finset.range (d + 1), eval y (R.coeff k) * u ^ k := by
    unfold revPoly
    rw [Polynomial.map_sum, poly_eval_finset_sum, Finset.mul_sum]
    have hbij : ∑ j ∈ Finset.range (d + 1),
        eval y (R.coeff (d - j)) * (u⁻¹) ^ j =
        ∑ k ∈ Finset.range (d + 1), (u⁻¹) ^ d * (eval y (R.coeff k) * u ^ k) := by
      refine Finset.sum_nbij' (fun j => d - j) (fun k => d - k)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun j hj => by have := Finset.mem_range.mp hj; omega)
        (fun k hk => by have := Finset.mem_range.mp hk; omega) ?_
      intro j hj
      have hle : j ≤ d := by have := Finset.mem_range.mp hj; omega
      have hpow : (u⁻¹) ^ d * u ^ (d - j) = (u⁻¹) ^ j := by
        have hd : (u⁻¹) ^ d = (u⁻¹) ^ j * (u⁻¹) ^ (d - j) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hd, mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one]
      calc eval y (R.coeff (d - j)) * (u⁻¹) ^ j
          = eval y (R.coeff (d - j)) * ((u⁻¹) ^ d * u ^ (d - j)) := by rw [hpow]
        _ = (u⁻¹) ^ d * (eval y (R.coeff (d - j)) * u ^ (d - j)) := by ring
    refine Eq.trans ?_ hbij
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d]
  rw [hrev, ← hexp, h0, mul_zero]

/-- **Generic Finite Fibers & Local Uniform Rational Weight Bounds** (`SEVEN-FLAG.md` §2, p. 125):
Given a dominant square polynomial map `f : Fin n → MvPolynomial (Fin n) ℝ` (witnessed by
`eval x₀ (jacobianMatrix f).det ≠ 0`) and ANY finite family of rational functions
`num l / den l` (`l : Fin m`) with nonzero polynomial denominators `den l ≠ 0`
(for example `1 / λ` and `1 / α`), there exists a single nonzero target polynomial
`C : MvPolynomial (Fin n) ℝ` whose nonzero locus `U = {y | eval y C ≠ 0}` is open and dense,
such that for every `y ∈ U`:
1. The real fiber `{x | f(x) = y}` is finite.
2. Every denominator `den l` is nonvanishing at every preimage in `{x | f(x) = y}`.
3. There is an open neighborhood `W ⊆ U` of `y` and a uniform constant `M > 0` such that
   for ALL `y' ∈ W` and ALL preimages `x` with `f(x) = y'`, every coordinate `|x i| ≤ M`,
   `eval x (den l) ≠ 0`, and `|eval x (num l) / eval x (den l)| ≤ M`. -/
theorem generic_uniform_rational_bounds_of_jacobian_det_ne_zero {n m : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℝ) {x₀ : Fin n → ℝ}
    (hdet : eval x₀ (jacobianMatrix f).det ≠ 0)
    (num den : Fin m → MvPolynomial (Fin n) ℝ)
    (hden : ∀ l : Fin m, den l ≠ 0) :
    ∃ C : MvPolynomial (Fin n) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin n → ℝ | eval y C ≠ 0} ∧
      Dense {y : Fin n → ℝ | eval y C ≠ 0} ∧
      ∀ y : Fin n → ℝ, eval y C ≠ 0 →
        ({x : Fin n → ℝ | (fun j => eval x (f j)) = y}).Finite ∧
        (∀ x : Fin n → ℝ, (fun j => eval x (f j)) = y → ∀ l : Fin m, eval x (den l) ≠ 0) ∧
        ∃ W : Set (Fin n → ℝ), IsOpen W ∧ y ∈ W ∧
          ∃ M : ℝ, 0 < M ∧ ∀ y' ∈ W, ∀ x : Fin n → ℝ, (fun j => eval x (f j)) = y' →
            (∀ i : Fin n, |x i| ≤ M) ∧
            (∀ l : Fin m, eval x (den l) ≠ 0 ∧ |eval x (num l) / eval x (den l)| ≤ M) := by
  classical
  have _ := algebraicIndependent_of_jacobian_det_ne_zero f hdet
  -- 1. Coordinate algebraic equations
  have hrel_coord : ∀ i : Fin n, ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
      P ≠ 0 ∧ aeval (Fin.cons (X i) f) P = 0 := fun i =>
    exists_nonzero_relation_of_gt (Nat.lt_succ_self n) (Fin.cons (X i) f)
  choose P hPne hP0 using hrel_coord
  let Q : Fin n → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => finSuccEquiv ℝ n (P i)
  have hQne : ∀ i : Fin n, Q i ≠ 0 := fun i h0 =>
    hPne i ((finSuccEquiv ℝ n).injective (by simpa [Q] using h0))
  let Ci : Fin n → MvPolynomial (Fin n) ℝ := fun i => (Q i).leadingCoeff
  have hCine : ∀ i : Fin n, Ci i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hQne i)
  -- 2. Denominator algebraic equations stripped of trailing X^k
  have hrel_den : ∀ l : Fin m, ∃ R0 : MvPolynomial (Fin (n + 1)) ℝ,
      R0 ≠ 0 ∧ aeval (Fin.cons (den l) f) R0 = 0 := fun l =>
    exists_nonzero_relation_of_gt (Nat.lt_succ_self n) (Fin.cons (den l) f)
  choose R0 hR0ne hR00 using hrel_den
  let Rpoly : Fin m → Polynomial (MvPolynomial (Fin n) ℝ) := fun l => finSuccEquiv ℝ n (R0 l)
  have hRpoly_ne : ∀ l : Fin m, Rpoly l ≠ 0 := fun l h0 =>
    hR0ne l ((finSuccEquiv ℝ n).injective (by simpa [Rpoly] using h0))
  have hstrip : ∀ l : Fin m, ∃ (k : ℕ) (R' : Polynomial (MvPolynomial (Fin n) ℝ)),
      Rpoly l = Polynomial.X ^ k * R' ∧ R'.coeff 0 ≠ 0 := fun l =>
    strip_X_pow_domain (Rpoly l).natDegree (Rpoly l) le_rfl (hRpoly_ne l)
  choose kpow R' hR'eq hR'c0 using hstrip
  let Dl : Fin m → MvPolynomial (Fin n) ℝ := fun l => (R' l).coeff 0
  have hDl_ne : ∀ l : Fin m, Dl l ≠ 0 := hR'c0
  -- Show R' l evaluated at (den l, f) vanishes identically in the domain MvPolynomial (Fin n) ℝ
  have hR'_van : ∀ l : Fin m,
      Polynomial.eval₂ (aeval f).toRingHom (den l) (R' l) = 0 := by
    intro l
    have h1 : Polynomial.eval₂ (aeval f).toRingHom (den l) (Rpoly l) = 0 := by
      have h2 := hR00 l
      have heq : ∀ Q0 : MvPolynomial (Fin (n + 1)) ℝ,
          aeval (Fin.cons (den l) f) Q0 =
            Polynomial.eval₂ (aeval f).toRingHom (den l) (finSuccEquiv ℝ n Q0) := by
        intro Q0
        induction Q0 using MvPolynomial.induction_on with
        | C a =>
          simp [finSuccEquiv_apply]
        | add p q hp hq =>
          simp [map_add, Polynomial.eval₂_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [finSuccEquiv_X_zero]
          · simp [finSuccEquiv_X_succ]
      exact (heq (R0 l)).symm.trans h2
    rw [hR'eq l, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hden l))
  -- Combined nonzero polynomial C
  let C : MvPolynomial (Fin n) ℝ := (∏ i : Fin n, Ci i) * (∏ l : Fin m, Dl l)
  have hCne : C ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => hCine i)
    (Finset.prod_ne_zero_iff.mpr fun l _ => hDl_ne l)
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_nonzero_locus hCne
  refine ⟨C, hCne, hopen, hdense, ?_⟩
  intro y hy
  rw [map_mul, map_prod, map_prod] at hy
  have hyCi : ∀ i : Fin n, eval y (Ci i) ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hy) i (Finset.mem_univ i)
  have hyDl : ∀ l : Fin m, eval y (Dl l) ≠ 0 :=
    fun l => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) l (Finset.mem_univ l)
  -- Helper: any preimage x of any y' satisfies (Q i).map (eval y') at x i = 0 and (R' l).map (eval y') at eval x (den l) = 0
  have hcoord_root : ∀ (y' : Fin n → ℝ) (x : Fin n → ℝ), (fun j => eval x (f j)) = y' →
      ∀ i : Fin n, ((Q i).map (eval y')).eval (x i) = 0 := by
    intro y' x hx i
    have hev : ((Q i).map (eval y')).eval (x i) = eval (Fin.cons (x i) y') (P i) :=
      (MvPolynomial.eval_eq_eval_mv_eval' y' (x i) (P i)).symm
    rw [hev]
    let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := Fin.cons (X i) f
    have hcomp : (fun k : Fin (n + 1) => eval x (g k)) = Fin.cons (x i) y' := by
      funext k; refine Fin.cases (by simp [g]) (fun j => by simpa [g] using congrFun hx j) k
    have hzero : eval x (aeval g (P i)) = 0 := by rw [hP0 i, map_zero]
    rwa [eval_aeval_eq, hcomp] at hzero
  have hden_root : ∀ (y' : Fin n → ℝ) (x : Fin n → ℝ), (fun j => eval x (f j)) = y' →
      ∀ l : Fin m, ((R' l).map (eval y')).eval (eval x (den l)) = 0 := by
    intro y' x hx l
    have hzero := congrArg (eval x) (hR'_van l)
    rw [map_zero] at hzero
    -- evaluate eval x on eval₂ (aeval f) (den l) (R' l)
    have hev2 : eval x (Polynomial.eval₂ (aeval f).toRingHom (den l) (R' l)) =
        ((R' l).map (eval y')).eval (eval x (den l)) := by
      rw [Polynomial.eval_map]
      induction (R' l) using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.eval₂_add, map_add, Polynomial.eval₂_add, hp, hq]
      | monomial k a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe]
        congr 1
        change eval x (aeval f a) = eval y' a
        rw [eval_aeval_eq, hx]
    rwa [← hev2]
  have hden_ne_of_Dl : ∀ (y' : Fin n → ℝ) (hy'D : ∀ l, eval y' (Dl l) ≠ 0)
      (x : Fin n → ℝ), (fun j => eval x (f j)) = y' → ∀ l : Fin m, eval x (den l) ≠ 0 := by
    intro y' hy'D x hx l h0
    have hr := hden_root y' x hx l
    have hc0_map : ((R' l).map (eval y')).eval 0 = eval y' (Dl l) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [h0, hc0_map] at hr
    exact hy'D l hr
  -- Part 1: Finite fiber at y
  have hfin : ({x : Fin n → ℝ | (fun j => eval x (f j)) = y}).Finite := by
    let qi : Fin n → Polynomial ℝ := fun i => (Q i).map (eval y)
    have hqine : ∀ i : Fin n, qi i ≠ 0 := by
      intro i h0
      have hc : ((Q i).map (eval y)).coeff (Q i).natDegree = 0 := by
        rw [show (Q i).map (eval y) = qi i from rfl, h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at hc
      exact hyCi i hc
    have hsub : {x : Fin n → ℝ | (fun j => eval x (f j)) = y} ⊆
        Set.pi Set.univ (fun i : Fin n => ((qi i).roots.toFinset : Set ℝ)) := by
      intro x hx i _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hqine i)]
      exact hcoord_root y x hx i
    exact (Set.Finite.pi fun i => Finset.finite_toSet _).subset hsub
  -- Part 2 & 3: Local uniform bound neighborhood W around y
  let coordBound (y' : Fin n → ℝ) : ℝ :=
    1 + ∑ i : Fin n, (1 + (∑ k ∈ Finset.range (Q i).natDegree, |eval y' ((Q i).coeff k)|) /
      |eval y' (Ci i)|)
  let invDenBound (y' : Fin n → ℝ) : ℝ :=
    1 + ∑ l : Fin m, (1 + (∑ k ∈ Finset.range (R' l).natDegree,
      |eval y' ((revPoly (R' l)).coeff k)|) / |eval y' (Dl l)|)
  have hcont_cb : ContinuousAt coordBound y := by
    unfold coordBound
    refine continuousAt_const.add (continuousAt_sum_finset Finset.univ fun i _ => ?_)
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (abs_ne_zero.mpr (hyCi i)))
    · exact continuousAt_sum_finset _ fun k _ =>
        (continuous_eval_mvPolynomial _).continuousAt.abs
    · exact (continuous_eval_mvPolynomial _).continuousAt.abs
  have hcont_idb : ContinuousAt invDenBound y := by
    unfold invDenBound
    refine continuousAt_const.add (continuousAt_sum_finset Finset.univ fun l _ => ?_)
    refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (abs_ne_zero.mpr (hyDl l)))
    · exact continuousAt_sum_finset _ fun k _ =>
        (continuous_eval_mvPolynomial _).continuousAt.abs
    · exact (continuous_eval_mvPolynomial _).continuousAt.abs
  let B1 : ℝ := coordBound y + 1
  let B2 : ℝ := invDenBound y + 1
  have hB1_pos : 0 < B1 := by
    dsimp [B1, coordBound]; positivity
  have hB2_pos : 0 < B2 := by
    dsimp [B2, invDenBound]; positivity
  have hev_U : ∀ᶠ y' in nhds y, eval y' C ≠ 0 :=
    hopen.mem_nhds (by simpa [C, map_mul, map_prod] using hy)
  have hev_cb : ∀ᶠ y' in nhds y, coordBound y' < B1 :=
    hcont_cb.eventually (gt_mem_nhds (by dsimp [B1]; linarith))
  have hev_idb : ∀ᶠ y' in nhds y, invDenBound y' < B2 :=
    hcont_idb.eventually (gt_mem_nhds (by dsimp [B2]; linarith))
  obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp (hev_U.and (hev_cb.and hev_idb))
  -- Bound polynomial numerators on the compact box [-B1, B1]^n
  let Kbox : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B1) B1)
  have hK_compact : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_ne : Kbox.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have hnum_bdd : ∀ l : Fin m, ∃ Nl : ℝ, 0 ≤ Nl ∧ ∀ x ∈ Kbox, |eval x (num l)| ≤ Nl := by
    intro l
    obtain ⟨x_max, _, hmax⟩ := hK_compact.exists_isMaxOn hK_ne
      ((continuous_eval_mvPolynomial (num l)).abs.continuousOn)
    exact ⟨|eval x_max (num l)|, abs_nonneg _, fun x hx => hmax hx⟩
  choose Nl hNl_nonneg hNl_bound using hnum_bdd
  let M : ℝ := B1 + (1 + ∑ l : Fin m, Nl l) * B2
  have hM_pos : 0 < M := by
    have hsumN : 0 ≤ ∑ l : Fin m, Nl l := Finset.sum_nonneg fun l _ => hNl_nonneg l
    dsimp [M]; nlinarith
  refine ⟨hfin, hden_ne_of_Dl y hyDl, W, hW_open, hyW, M, hM_pos, ?_⟩
  intro y' hy'W x hx
  obtain ⟨hy'C, hy'B1, hy'B2⟩ := hW_sub hy'W
  rw [map_mul, map_prod, map_prod] at hy'C
  have hy'Ci : ∀ i : Fin n, eval y' (Ci i) ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hy'C) i (Finset.mem_univ i)
  have hy'Dl : ∀ l : Fin m, eval y' (Dl l) ≠ 0 :=
    fun l => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy'C) l (Finset.mem_univ l)
  have hx_le_B1 : ∀ i : Fin n, |x i| ≤ B1 := by
    intro i
    have hdeg_q : ((Q i).map (eval y')).natDegree ≤ (Q i).natDegree := Polynomial.natDegree_map_le
    have hlead_q : ((Q i).map (eval y')).coeff (Q i).natDegree ≠ 0 := by
      rw [Polynomial.coeff_map]; exact hy'Ci i
    have hrb := root_abs_le_one_add_sum_div hdeg_q hlead_q (hcoord_root y' x hx i)
    simp only [Polynomial.coeff_map] at hrb
    have hle_sum : 1 + (∑ k ∈ Finset.range (Q i).natDegree, |eval y' ((Q i).coeff k)|) /
        |eval y' (Ci i)| ≤ coordBound y' := by
      unfold coordBound
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin n => 1 + (∑ k ∈ Finset.range (Q j).natDegree, |eval y' ((Q j).coeff k)|) /
          |eval y' (Ci j)|)
        (fun j _ => add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)))
        (Finset.mem_univ i)
      dsimp [Ci] at hsingle ⊢
      linarith
    exact (hrb.trans hle_sum).trans hy'B1.le
  have hx_in_K : x ∈ Kbox := fun i _ => abs_le.mp (hx_le_B1 i)
  have hsumN_nonneg : 0 ≤ (1 + ∑ l : Fin m, Nl l) * B2 :=
    mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => hNl_nonneg l)) hB2_pos.le
  refine ⟨fun i => (hx_le_B1 i).trans (by dsimp [M]; linarith), ?_⟩
  intro l
  have hden_nz : eval x (den l) ≠ 0 := hden_ne_of_Dl y' hy'Dl x hx l
  refine ⟨hden_nz, ?_⟩
  have hrev_root : (((revPoly (R' l)).map (eval y')).eval (eval x (den l))⁻¹) = 0 :=
    revPoly_eval_inv_eq_zero (R' l) y' hden_nz (hden_root y' x hx l)
  have hrev_deg : ((revPoly (R' l)).map (eval y')).natDegree ≤ (R' l).natDegree :=
    Polynomial.natDegree_map_le.trans (revPoly_natDegree_le (R' l))
  have hrev_lead : ((revPoly (R' l)).map (eval y')).coeff (R' l).natDegree ≠ 0 := by
    rw [Polynomial.coeff_map, revPoly_coeff_top]; exact hy'Dl l
  have hinv_rb := root_abs_le_one_add_sum_div hrev_deg hrev_lead hrev_root
  simp only [Polynomial.coeff_map] at hinv_rb; rw [revPoly_coeff_top] at hinv_rb
  have hinv_le_B2 : |(eval x (den l))⁻¹| ≤ B2 := by
    have hsingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin m => 1 + (∑ k ∈ Finset.range (R' j).natDegree,
        |eval y' ((revPoly (R' j)).coeff k)|) / |eval y' (Dl j)|)
      (fun j _ => add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)))
      (Finset.mem_univ l)
    have h1 : 1 + (∑ k ∈ Finset.range (R' l).natDegree,
        |eval y' ((revPoly (R' l)).coeff k)|) / |eval y' (Dl l)| ≤ invDenBound y' := by
      unfold invDenBound; linarith
    exact (hinv_rb.trans h1).trans hy'B2.le
  have hnum_le : |eval x (num l)| ≤ 1 + ∑ j : Fin m, Nl j := by
    have h1 := hNl_bound l x hx_in_K
    have h2 := Finset.single_le_sum (s := Finset.univ) (f := Nl)
      (fun j _ => hNl_nonneg j) (Finset.mem_univ l)
    linarith
  rw [div_eq_mul_inv, abs_mul]
  have hprod_le : |eval x (num l)| * |(eval x (den l))⁻¹| ≤ (1 + ∑ j : Fin m, Nl j) * B2 :=
    mul_le_mul hnum_le hinv_le_B2 (abs_nonneg _)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hNl_nonneg j))
  dsimp [M]
  linarith [hB1_pos]

end Ch6Upper.GenericFiniteFibers
