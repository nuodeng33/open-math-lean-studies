module

public import MAISParametricElimination
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-!
# Real quantifier elimination

Each existential step eliminates the distinguished `none` coordinate.
The resulting tree of polynomial signs can be used as the input to the
next elimination. Universal quantification follows by negation.
-/

open SignType Filter Set
open scoped Topology Polynomial
open MAIS.PolynomialBranches MAIS.ParametricPolynomials MAIS.ParametricElimination MAIS.PolynomialSigns
open scoped Polynomial

namespace MAIS.RealQuantifierElimination

noncomputable section

def tests {ι : Type*} : SignTree ι Bool → List (MvPolynomial ι ℚ)
  | .leaf _ => []
  | .test p next => p :: (tests (next (-1)) ++ tests (next 0) ++ tests (next 1))

private theorem mem_tests_branch {ι : Type*} (p : MvPolynomial ι ℚ) (next : SignType → SignTree ι Bool)
    (s : SignType) {q : MvPolynomial ι ℚ}
    (h : q ∈ tests (next s)) : q ∈ tests (.test p next) := by
  simp only [tests, List.mem_cons, List.mem_append]
  cases s with
  | neg => exact Or.inr (Or.inl (Or.inl h))
  | zero => exact Or.inr (Or.inl (Or.inr h))
  | pos => exact Or.inr (Or.inr h)

def runWithSigns {ι : Type*} (s : MvPolynomial ι ℚ → SignType) : SignTree ι Bool → Bool
  | .leaf b => b
  | .test p next => runWithSigns s (next (s p))

private theorem runWithSigns_agrees {ι : Type*} (t : SignTree ι Bool)
    (s : MvPolynomial ι ℚ → SignType) (x : ι → ℝ)
    (hs : ∀ p ∈ tests t, s p = sign (MvPolynomial.aeval x p)) :
    runWithSigns s t = t.run x := by
  induction t with
  | leaf => rfl
  | test p next ih =>
    have hp : s p = sign (MvPolynomial.aeval x p) := hs p (by simp [tests])
    rw [runWithSigns, SignTree.run_test, hp]
    exact ih _ (fun q hq => hs q (mem_tests_branch p next _ hq))

def indexedSigns {ι : Type*} (l : List (MvPolynomial ι ℚ))
    (s : Fin l.length → SignType) (p : MvPolynomial ι ℚ) : SignType := by
  classical
  exact if h : p ∈ l then s ⟨l.idxOf p, List.idxOf_lt_length_iff.mpr h⟩ else 0

private theorem indexedSigns_agrees {ι : Type*} (l : List (MvPolynomial ι ℚ))
    (s : MvPolynomial ι ℚ → SignType) (p : MvPolynomial ι ℚ) (h : p ∈ l) :
    indexedSigns l (fun i => s (l.get i)) p = s p := by
  classical
  simp only [indexedSigns, dite_eq_left h, List.idxOf_get]

def splitPolynomial {ι : Type*} (p : MvPolynomial (Option ι) ℚ) : Coefficients ι :=
  let q := MvPolynomial.optionEquivLeft ℚ ι p
  List.ofFn fun i : Fin (q.natDegree + 1) => Expr.polynomial (q.coeff i.val)

private theorem specialize_splitPolynomial {ι : Type*} (x : ι → ℝ)
    (p : MvPolynomial (Option ι) ℚ) :
    specialize x (splitPolynomial p) =
      (MvPolynomial.optionEquivLeft ℚ ι p).map (MvPolynomial.aeval x).toRingHom := by
  let q := MvPolynomial.optionEquivLeft ℚ ι p
  ext k
  rw [coeff_specialize, Polynomial.coeff_map]
  change Expr.eval x ((List.ofFn (fun i : Fin (q.natDegree + 1) =>
    Expr.polynomial (q.coeff i.val)))[k]?.getD 0) = _
  rw [List.getElem?_ofFn]
  split_ifs with hk
  · rfl
  · have hz : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    change Expr.eval x 0 = MvPolynomial.aeval x (q.coeff k)
    rw [hz, map_zero, Expr.eval_zero]

private theorem eval_splitPolynomial {ι : Type*} (x : ι → ℝ) (t : ℝ)
    (p : MvPolynomial (Option ι) ℚ) :
    (specialize x (splitPolynomial p)).eval t =
      MvPolynomial.aeval (fun i => Option.elim i t x) p := by
  rw [specialize_splitPolynomial]
  let f : MvPolynomial (Option ι) ℚ →+* ℝ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (MvPolynomial.aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℝ).toRingHom).comp
      (MvPolynomial.optionEquivLeft ℚ ι).toRingEquiv.toRingHom)
  let g : MvPolynomial (Option ι) ℚ →+* ℝ :=
    (MvPolynomial.aeval (fun i => Option.elim i t x)).toRingHom
  change f p = g p
  have hs : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, g, MvPolynomial.optionEquivLeft_C]
    · intro i
      cases i <;> simp [f, g, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
  rw [hs]

/-- Project the accepted set along one real coordinate. -/
def project {ι : Type*} (t : SignTree (Option ι) Bool) : SignTree ι Bool :=
  compileExists (fun i : Fin (tests t).length => splitPolynomial ((tests t).get i))
    (fun s => runWithSigns (indexedSigns (tests t) s) t)

theorem project_correct {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ) :
    (project t).run x = true ↔ ∃ y : ℝ, t.run (fun i => Option.elim i y x) = true := by
  unfold project
  rw [compileExists_correct]
  apply exists_congr
  intro y
  let s := fun p : MvPolynomial (Option ι) ℚ => sign (MvPolynomial.aeval (fun i => Option.elim i y x) p)
  have hs : signs (fun i : Fin (tests t).length => specialize x (splitPolynomial ((tests t).get i))) y =
      fun i => s ((tests t).get i) := by
    funext i
    exact congrArg sign (eval_splitPolynomial x y ((tests t).get i))
  rw [hs, runWithSigns_agrees t _ (fun i => Option.elim i y x)
    (fun p hp => indexedSigns_agrees (tests t) s p hp)]

/-- Once the parameters are fixed, the sign tests determine a finite
list of real algebraic root tests in the last variable. Zero tests have
an empty root list and keep their constant truth value. -/
def testRoots {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ) : Finset ℝ := by
  classical
  exact (tests t).toFinset.biUnion fun p => (specialize x (splitPolynomial p)).roots.toFinset

private theorem polynomial_sign_eventually_eq (p : ℝ[X]) {z : ℝ}
    (hz : z ∉ p.roots.toFinset) : ∀ᶠ y in 𝓝 z, sign (p.eval y) = sign (p.eval z) := by
  by_cases hp : p = 0
  · subst p
    exact Eventually.of_forall fun _ => by simp
  have hzn : p.eval z ≠ 0 := fun he =>
    hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))
  rcases hzn.lt_or_gt with hn | hpos
  · have he : ∀ᶠ y in 𝓝 z, p.eval y < 0 := p.continuous.continuousAt.eventually (gt_mem_nhds hn)
    filter_upwards [he] with y hy using (sign_neg hy).trans (sign_neg hn).symm
  · have he : ∀ᶠ y in 𝓝 z, 0 < p.eval y := p.continuous.continuousAt.eventually (lt_mem_nhds hpos)
    filter_upwards [he] with y hy using (sign_pos hy).trans (sign_pos hpos).symm

private theorem run_eventually_eq_of_not_mem_testRoots {ι : Type*} (t : SignTree (Option ι) Bool)
    (x : ι → ℝ) {z : ℝ} (hz : z ∉ testRoots t x) :
    ∀ᶠ y in 𝓝 z, t.run (fun i => Option.elim i y x) = t.run (fun i => Option.elim i z x) := by
  classical
  let values (y : ℝ) (p : MvPolynomial (Option ι) ℚ) :=
    sign (MvPolynomial.aeval (fun i => Option.elim i y x) p)
  have hs : ∀ᶠ y in 𝓝 z, ∀ p ∈ (tests t).toFinset, values y p = values z p := by
    apply (eventually_all_finset _).mpr
    intro p hp
    have hn : z ∉ (specialize x (splitPolynomial p)).roots.toFinset :=
      fun hr => hz (Finset.mem_biUnion.mpr ⟨p,hp,hr⟩)
    simp only [values, ← eval_splitPolynomial]
    exact polynomial_sign_eventually_eq _ hn
  filter_upwards [hs] with y hy
  have he := runWithSigns_agrees t (values z) (fun i => Option.elim i y x)
    (fun p hp => (hy p (List.mem_toFinset.mpr hp)).symm)
  rw [← he]
  exact runWithSigns_agrees t (values z) (fun i => Option.elim i z x) (fun _ _ => rfl)

/-- An accepted point in a finite solution set is a root of at least one
specialized sign-test polynomial. This gives a finite extraction rule
without any assumption about isolated points in the quantified variables. -/
theorem mem_testRoots_of_finite {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ)
    (hf : {y : ℝ | t.run (fun i => Option.elim i y x) = true}.Finite)
    {z : ℝ} (hz : t.run (fun i => Option.elim i z x) = true) :
    z ∈ testRoots t x := by
  by_contra hn
  have he := run_eventually_eq_of_not_mem_testRoots t x hn
  have hnbr : {y : ℝ | t.run (fun i => Option.elim i y x) = true} ∈ 𝓝 z :=
    he.mono fun y hy => hy.trans hz
  exact (infinite_of_mem_nhds z hnbr) hf

/-- Extract the finite accepted values by filtering the specialized real
roots through the original sign tree. -/
def finiteValues {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ) : Finset ℝ :=
  (testRoots t x).filter fun y => t.run (fun i => Option.elim i y x) = true

theorem mem_finiteValues_iff {ι : Type*} (t : SignTree (Option ι) Bool) (x : ι → ℝ)
    (hf : {y : ℝ | t.run (fun i => Option.elim i y x) = true}.Finite) (z : ℝ) :
    z ∈ finiteValues t x ↔ t.run (fun i => Option.elim i z x) = true := by
  rw [finiteValues, Finset.mem_filter]
  exact ⟨And.right, fun hz => ⟨mem_testRoots_of_finite t x hf hz, hz⟩⟩

/-- Formulas of ordered rings with rational coefficients. The parameters
are indexed by `ι`; a bound variable extends this type with `none`. -/
inductive Formula : Type u → Type (u + 1)
  | constant {ι : Type u} (b : Bool) : Formula ι
  | atom {ι : Type u} (p : MvPolynomial ι ℚ) (s : SignType) : Formula ι
  | not {ι : Type u} (body : Formula ι) : Formula ι
  | and {ι : Type u} (left right : Formula ι) : Formula ι
  | exists_ {ι : Type u} (body : Formula (Option ι)) : Formula ι

namespace Formula

def Holds {ι : Type u} : Formula ι → (ι → ℝ) → Prop
  | .constant b, _ => b = true
  | .atom p s, x => sign (MvPolynomial.aeval x p) = s
  | .not f, x => ¬f.Holds x
  | .and p q, x => p.Holds x ∧ q.Holds x
  | .exists_ f, x => ∃ y : ℝ, f.Holds (fun i => Option.elim i y x)

def forall_ {ι : Type u} (body : Formula (Option ι)) : Formula ι := .not (.exists_ (.not body))

/-- Substitute free variable names, preserving every bound coordinate. -/
def rename {ι κ : Type u} (substitute : ι → κ) : Formula ι → Formula κ
  | .constant b => .constant b
  | .atom p s => .atom (MvPolynomial.rename substitute p) s
  | .not f => .not (f.rename substitute)
  | .and f g => .and (f.rename substitute) (g.rename substitute)
  | .exists_ f => .exists_ (f.rename (Option.map substitute))

@[simp] theorem holds_rename {ι κ : Type u} (f : Formula ι) (substitute : ι → κ) (x : κ → ℝ) :
    (f.rename substitute).Holds x ↔ f.Holds (x ∘ substitute) := by
  induction f generalizing κ with
  | constant => rfl
  | atom p s => simp only [rename, Holds, MvPolynomial.aeval_rename]
  | not f ih => simp only [rename, Holds, ih]
  | and f g ihf ihg => simp only [rename, Holds, ihf, ihg]
  | exists_ f ih =>
    simp only [rename, Holds, ih]
    apply exists_congr
    intro y
    have h : (fun i => Option.elim i y x) ∘ Option.map substitute =
        fun i => Option.elim i y (x ∘ substitute) := by
      funext i
      cases i <;> rfl
    rw [h]

/-- Conjoin one formula per element of a finite type. -/
def allFinite {ι : Type u} {α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  (Finset.univ : Finset α).toList.foldr (fun a acc => .and (f a) acc) (.constant true)

@[simp] theorem holds_allFinite {ι : Type u} {α : Type*} [Fintype α]
    (f : α → Formula ι) (x : ι → ℝ) : (allFinite f).Holds x ↔ ∀ a, (f a).Holds x := by
  have h (l : List α) :
      (l.foldr (fun a acc => Formula.and (f a) acc) (Formula.constant true)).Holds x ↔
        ∀ a ∈ l, (f a).Holds x := by
    induction l with
    | nil => simp [Holds]
    | cons a l ih => simp [Holds, ih]
  simp [allFinite, h]

/-- Disjoin one formula per element of a finite type. -/
def anyFinite {ι : Type u} {α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  .not (allFinite fun a => .not (f a))

@[simp] theorem holds_anyFinite {ι : Type u} {α : Type*} [Fintype α]
    (f : α → Formula ι) (x : ι → ℝ) : (anyFinite f).Holds x ↔ ∃ a, (f a).Holds x := by
  classical
  simp only [anyFinite, Holds, holds_allFinite, not_forall, not_not]

/-- Reindex a leading real variable so it can be bound by `Formula.exists_`. -/
def leadingVariable {ι : Type u} {n : ℕ} : Fin (n + 1) ⊕ ι → Option (Fin n ⊕ ι) :=
  Sum.elim (Fin.cases none (some ∘ Sum.inl)) (some ∘ Sum.inr)

/-- Quantify a finite vector of reals, retaining the other coordinates. -/
def existsFin {ι : Type u} : {n : ℕ} → Formula (Fin n ⊕ ι) → Formula ι
  | 0, f => f.rename (Sum.elim Fin.elim0 id)
  | _ + 1, f => existsFin (.exists_ (f.rename leadingVariable))

@[simp] theorem holds_existsFin {ι : Type u} {n : ℕ}
    (f : Formula (Fin n ⊕ ι)) (x : ι → ℝ) :
    (existsFin f).Holds x ↔ ∃ v : Fin n → ℝ, f.Holds (Sum.elim v x) := by
  induction n with
  | zero =>
    rw [existsFin, holds_rename]
    have h (v : Fin 0 → ℝ) : Sum.elim v x = x ∘ Sum.elim Fin.elim0 id := by
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
    exact ⟨fun hf => ⟨Fin.elim0, by simpa only [h] using hf⟩,
      fun ⟨v, hv⟩ => by simpa only [h] using hv⟩
  | succ n ih =>
    simp only [existsFin, ih, Holds, holds_rename]
    have h (a : ℝ) (v : Fin n → ℝ) :
        ((fun j => j.elim a (Sum.elim v x)) ∘ leadingVariable) =
          Sum.elim (Fin.cons a v) x := by
      funext i
      rcases i with i | i
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    simp_rw [h]
    exact ⟨fun ⟨v, a, ha⟩ => ⟨Fin.cons a v, ha⟩,
      fun ⟨v, hv⟩ => ⟨Fin.tail v, v 0, by rwa [Fin.cons_self_tail]⟩⟩

/-- Expand a finite sign computation into an equivalent formula. -/
def ofSignTree {ι : Type u} : SignTree ι Bool → Formula ι
  | .leaf b => .constant b
  | .test p next => anyFinite fun s : SignType => .and (.atom p s) (ofSignTree (next s))

@[simp] theorem holds_ofSignTree {ι : Type u} (t : SignTree ι Bool) (x : ι → ℝ) :
    (ofSignTree t).Holds x ↔ t.run x = true := by
  induction t with
  | leaf b => rfl
  | test p next ih =>
    simp only [ofSignTree, holds_anyFinite, Holds, ih, SignTree.run_test]
    constructor
    · rintro ⟨_, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, rfl, h⟩

/-- Compile a real formula into a quantifier-free tree of polynomial signs. -/
def eliminate {ι : Type u} : Formula ι → SignTree ι Bool
  | .constant b => .leaf b
  | .atom p s => .test p fun actual => .leaf (actual == s)
  | .not f => f.eliminate.bind fun v => .leaf (!v)
  | .and f g => f.eliminate.bind fun v => g.eliminate.bind fun w => .leaf (v && w)
  | .exists_ f => project f.eliminate

/-- A finite polynomial-sign tree is equivalent to the original formula
at every real assignment of the free parameters. -/
theorem eliminate_correct {ι : Type u} (f : Formula ι) (x : ι → ℝ) :
    f.eliminate.run x = true ↔ f.Holds x := by
  induction f with
  | constant => rfl
  | atom p s => simp [eliminate, Holds]
  | not f ih => simp [eliminate, Holds, ← ih]
  | and f g ihf ihg => simp [eliminate, Holds, ihf, ihg]
  | exists_ f ih =>
    rw [eliminate, project_correct]
    exact exists_congr fun y => ih _

end Formula

end

#print axioms MAIS.RealQuantifierElimination.project_correct
#print axioms MAIS.RealQuantifierElimination.Formula.eliminate_correct
#print axioms MAIS.RealQuantifierElimination.mem_finiteValues_iff

end MAIS.RealQuantifierElimination
