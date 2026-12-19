module

public import MAISPolynomialBranches
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Polynomials in the eliminated variable

Coefficients are expressions in the remaining parameters, in increasing
degree order. Leading coefficients are chosen after testing the signs
of the symbolic coefficients, so specialization can lower the degree
or make an entire polynomial vanish.
-/

open Polynomial SignType
open MAIS.PolynomialBranches
open scoped Polynomial

namespace MAIS.ParametricPolynomials

noncomputable section

abbrev Coefficients (ι : Type*) := List (Expr ι)

def specialize {ι : Type*} (x : ι → ℝ) : Coefficients ι → ℝ[X]
  | [] => 0
  | h :: t => C (h.eval x) + X * specialize x t

@[simp] theorem specialize_nil {ι : Type*} (x : ι → ℝ) :
    specialize x [] = 0 := rfl

@[simp] theorem specialize_cons {ι : Type*} (x : ι → ℝ) (h : Expr ι) (t : Coefficients ι) :
    specialize x (h :: t) = C (h.eval x) + X * specialize x t := rfl

def add {ι : Type*} : Coefficients ι → Coefficients ι → Coefficients ι
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def neg {ι : Type*} (p : Coefficients ι) : Coefficients ι := p.map (-·)

def scale {ι : Type*} (a : Expr ι) (p : Coefficients ι) : Coefficients ι := p.map (a * ·)

def mul {ι : Type*} : Coefficients ι → Coefficients ι → Coefficients ι
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def derivative {ι : Type*} : Coefficients ι → Coefficients ι :=
  List.rec (motive := fun _ => Coefficients ι) [] (fun _ p dp => add p (0 :: dp))

private theorem derivative_nil {ι : Type*} :
    derivative ([] : Coefficients ι) = [] := rfl
private theorem derivative_cons {ι : Type*} (a : Expr ι) (p : Coefficients ι) :
    derivative (a :: p) = add p (0 :: derivative p) := rfl


def monomial {ι : Type*} (n : ℕ) (a : Expr ι) : Coefficients ι :=
  List.replicate n 0 ++ [a]

@[simp] theorem specialize_add {ι : Type*} (x : ι → ℝ) (p q : Coefficients ι) :
    specialize x (add p q) = specialize x p + specialize x q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      simp only [add, specialize_cons, Expr.eval_add, map_add, ih, mul_add]
      abel

@[simp] theorem specialize_neg {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    specialize x (neg p) = -specialize x p := by
  induction p with
  | nil => simp [neg]
  | cons a p ih =>
    change specialize x (-a :: neg p) = _
    simp only [specialize_cons, Expr.eval_neg, map_neg, ih, mul_neg, neg_add]

@[simp] theorem specialize_scale {ι : Type*} (x : ι → ℝ) (a : Expr ι) (p : Coefficients ι) :
    specialize x (scale a p) = C (a.eval x) * specialize x p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    change specialize x (a * b :: scale a p) = _
    simp only [specialize_cons, Expr.eval_mul, map_mul, ih, mul_add]
    ring

@[simp] theorem specialize_mul {ι : Type*} (x : ι → ℝ) (p q : Coefficients ι) :
    specialize x (mul p q) = specialize x p * specialize x q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, specialize_add, specialize_scale, specialize_cons, Expr.eval_zero, map_zero,
      zero_add, ih]
    ring

@[simp] theorem specialize_derivative {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    specialize x (derivative p) = (specialize x p).derivative := by
  induction p with
  | nil => simp [derivative_nil]
  | cons a p ih =>
    simp [derivative_cons, ih, derivative_mul]

@[simp] theorem specialize_monomial {ι : Type*} (x : ι → ℝ) (n : ℕ) (a : Expr ι) :
    specialize x (monomial n a) = Polynomial.monomial n (a.eval x) := by
  induction n with
  | zero => simp [monomial, ← C_mul_X_pow_eq_monomial]
  | succ n ih =>
    change specialize x (0 :: monomial n a) = _
    simp only [specialize_cons, Expr.eval_zero, map_zero, zero_add, ih]
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ']
    ring

theorem coeff_specialize {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) (k : ℕ) :
    (specialize x p).coeff k = (p[k]?.getD 0).eval x := by
  induction p generalizing k with
  | nil => simp
  | cons a p ih =>
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul, ih]

theorem degree_specialize_lt_length {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    (specialize x p).degree < (p.length : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [coeff_specialize, List.getElem?_eq_none (by omega)]
  exact Expr.eval_zero x

/-- Inspect the leading nonzero coefficient at the given specialization. -/
def leading {ι : Type*} : Coefficients ι → SignTree ι (Option (ℕ × Expr ι)) :=
  List.rec (motive := fun _ => SignTree ι (Option (ℕ × Expr ι))) (.leaf none)
    (fun a _ prev => prev.bind fun op =>
      op.elim (a.signTree.bind fun s => if s = 0 then .leaf none else .leaf (some (0, a)))
        (fun nc => .leaf (some (nc.1 + 1, nc.2))))

private theorem leading_cons {ι : Type*} (a : Expr ι) (p : Coefficients ι) :
    leading (a :: p) = ((leading p).bind fun
      | some (n, c) => .leaf (some (n + 1, c))
      | none => a.signTree.bind fun s =>
        if s = 0 then .leaf none else .leaf (some (0, a))) := by
  apply congrArg (fun f => (leading p).bind f)
  funext o
  cases o with
  | none => rfl
  | some nc => cases nc; rfl


theorem leading_correct {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    match (leading p).run x with
    | none => specialize x p = 0
    | some (n, c) =>
      (specialize x p).degree = n ∧ (specialize x p).leadingCoeff = c.eval x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [leading_cons, SignTree.run_bind, specialize_cons]
    cases hp : (leading p).run x with
    | none =>
      rw [hp] at ih
      change specialize x p = 0 at ih
      simp only [SignTree.run_bind, Expr.run_signTree, ih, mul_zero, add_zero]
      split_ifs with h
      · simp [sign_eq_zero_iff.mp h]
      · simp [degree_C, mt sign_eq_zero_iff.mpr h]
    | some pair =>
      obtain ⟨n, c⟩ := pair
      rw [hp] at ih
      change (specialize x p).degree = n ∧ (specialize x p).leadingCoeff = c.eval x at ih
      simp only [SignTree.run_leaf]
      have hdeg : (X * specialize x p).degree = (↑(n + 1) : WithBot ℕ) := by
        rw [degree_mul, degree_X, ih.1, Nat.cast_add, Nat.cast_one, add_comm]
      have hlt : (C (a.eval x)).degree < (X * specialize x p).degree :=
        degree_C_le.trans_lt (hdeg.symm ▸ WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ n))
      exact ⟨(degree_add_eq_right_of_degree_lt hlt).trans hdeg,
        by rw [leadingCoeff_add_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_X,
          one_mul, ih.2]⟩

def divModFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι →
    SignTree ι (Coefficients ι × Coefficients ι) :=
  Nat.rec (motive := fun _ => Coefficients ι → Coefficients ι →
      SignTree ι (Coefficients ι × Coefficients ι))
    (fun p _ => .leaf ([], p))
    (fun _ ih p q => (leading q).bind fun oq =>
      oq.elim (.leaf ([], p)) fun mb =>
        (leading p).bind fun op =>
          op.elim (.leaf ([], p)) fun na =>
            if na.1 < mb.1 then .leaf ([], p)
            else
              let term := monomial (na.1 - mb.1) (na.2 / mb.2)
              let residual := add p (neg (mul q term))
              (ih residual q).bind fun result => .leaf (add term result.1, result.2))

private theorem divModFuel_zero {ι : Type*} (p q : Coefficients ι) :
    divModFuel 0 p q = .leaf ([], p) := rfl

private theorem divModFuel_succ {ι : Type*} (fuel : ℕ) (p q : Coefficients ι) :
    divModFuel (fuel + 1) p q = (((leading q).bind fun
    | none => .leaf ([], p)
    | some (m, b) => (leading p).bind fun
      | none => .leaf ([], p)
      | some (n, a) =>
        if n < m then .leaf ([], p)
        else
          let term := monomial (n - m) (a / b)
          let residual := add p (neg (mul q term))
          (divModFuel fuel residual q).bind fun result =>
            .leaf (add term result.1, result.2))) := by
  apply congrArg (fun f => (leading q).bind f)
  funext oq
  cases oq with
  | none => rfl
  | some mb =>
    obtain ⟨m, b⟩ := mb
    apply congrArg (fun f => (leading p).bind f)
    funext op
    cases op with
    | none => rfl
    | some na =>
      obtain ⟨n, a⟩ := na
      rfl

/-- Long division after specialization, including a zero divisor. -/
def divMod {ι : Type*} (p q : Coefficients ι) :
    SignTree ι (Coefficients ι × Coefficients ι) :=
  divModFuel p.length p q

private theorem divModFuel_zero_right {ι : Type*} (x : ι → ℝ) (fuel : ℕ) (p q : Coefficients ι)
    (hq : specialize x q = 0) :
    (divModFuel fuel p q).run x = ([], p) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have h := leading_correct x q
    cases he : (leading q).run x with
    | none => simp [divModFuel_succ, he]
    | some pair =>
      obtain ⟨m, b⟩ := pair
      rw [he] at h
      simpa [hq] using h.1

private theorem divModFuel_spec {ι : Type*} (x : ι → ℝ) (fuel : ℕ)
    (p q : Coefficients ι) (hp : (specialize x p).degree < (fuel : WithBot ℕ))
    (hq : specialize x q ≠ 0) :
    let res := (divModFuel fuel p q).run x
    specialize x q * specialize x res.1 + specialize x res.2 = specialize x p ∧
      (specialize x res.2).degree < (specialize x q).degree := by
  induction fuel generalizing p with
  | zero =>
    have hz : specialize x p = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn, Nat.cast_zero] at hp
      exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _))) hp
    simp [divModFuel_zero, hz]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hq)
  | succ fuel ih =>
    have hleadQ := leading_correct x q
    simp only [divModFuel_succ, SignTree.run_bind]
    cases hqr : (leading q).run x with
    | none =>
      rw [hqr] at hleadQ
      exact (hq hleadQ).elim
    | some pairQ =>
      obtain ⟨m, b⟩ := pairQ
      rw [hqr] at hleadQ
      simp only [SignTree.run_bind]
      have hleadP := leading_correct x p
      cases hpr : (leading p).run x with
      | none =>
        rw [hpr] at hleadP
        simp [hleadP]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hq)
      | some pairP =>
        obtain ⟨n, a⟩ := pairP
        rw [hpr] at hleadP
        dsimp only at hleadP hleadQ ⊢
        split_ifs with hnm
        · simp only [SignTree.run_leaf, specialize_nil, mul_zero, zero_add, true_and]
          rw [hleadP.1, hleadQ.1]
          exact WithBot.coe_lt_coe.mpr hnm
        · let term := monomial (n - m) (a / b)
          let residual := add p (neg (mul q term))
          have ha : specialize x p ≠ 0 := by
            intro hz
            simp [hz] at hleadP
          have hb : b.eval x ≠ 0 := hleadQ.2 ▸ leadingCoeff_ne_zero.mpr hq
          have ha' : a.eval x ≠ 0 := hleadP.2 ▸ leadingCoeff_ne_zero.mpr ha
          have ht : specialize x term = Polynomial.monomial (n - m) (a.eval x / b.eval x) := by
            simp [term]
          have hdeg : (specialize x q * specialize x term).degree = (specialize x p).degree := by
            rw [ht, degree_mul, hleadQ.1, degree_monomial _ (div_ne_zero ha' hb), hleadP.1,
              ← Nat.cast_add]
            congr 1
            omega
          have hlc : (specialize x q * specialize x term).leadingCoeff =
              (specialize x p).leadingCoeff := by
            rw [ht, leadingCoeff_mul, leadingCoeff_monomial, hleadQ.2, hleadP.2]
            field_simp
          have hres : specialize x residual = specialize x p - specialize x q * specialize x term := by
            simp [residual, sub_eq_add_neg]
          have hlt : (specialize x residual).degree < (specialize x p).degree := by
            rw [hres]
            exact degree_sub_lt hdeg.symm ha hlc.symm
          have hbound : (specialize x residual).degree < (fuel : WithBot ℕ) := by
            rw [hleadP.1] at hp
            have hn : n < fuel + 1 := WithBot.coe_lt_coe.mp hp
            rw [hleadP.1] at hlt
            exact hlt.trans_le (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn))
          have hr := ih residual hbound
          dsimp only at hr
          simp only [SignTree.run_bind, SignTree.run_leaf, specialize_add]
          refine ⟨?_, hr.2⟩
          rw [mul_add, add_assoc, hr.1, hres]
          ring

private theorem quotient_of_decomposition {p q u v : ℝ[X]} (hq : q ≠ 0)
    (he : q * u + v = p) (hv : v.degree < q.degree) :
    u = p / q ∧ v = p % q := by
  have hr : (p % q).degree < q.degree := EuclideanDomain.mod_lt p hq
  have hd := EuclideanDomain.div_add_mod p q
  have hdiff : q * (u - p / q) = p % q - v := by linear_combination he - hd
  have hlt : (p % q - v).degree < q.degree :=
    (degree_sub_le _ _).trans_lt (max_lt hr hv)
  have hu : u = p / q := by
    by_contra hneq
    exact (not_lt_of_ge (degree_le_mul_left _ (sub_ne_zero.mpr hneq))) (hdiff.symm ▸ hlt)
  exact ⟨hu, by linear_combination he - hd - q * hu⟩

theorem divMod_correct {ι : Type*} (x : ι → ℝ) (p q : Coefficients ι) :
    let res := (divMod p q).run x
    specialize x res.1 = specialize x p / specialize x q ∧
      specialize x res.2 = specialize x p % specialize x q := by
  unfold divMod
  by_cases hq : specialize x q = 0
  · rw [divModFuel_zero_right x _ _ _ hq]
    simp [hq]
  · have h := divModFuel_spec x p.length p q (degree_specialize_lt_length x p) hq
    exact quotient_of_decomposition hq h.1 h.2

def gcdFuel {ι : Type*} : ℕ → Coefficients ι → Coefficients ι → SignTree ι (Coefficients ι) :=
  Nat.rec (motive := fun _ => Coefficients ι → Coefficients ι → SignTree ι (Coefficients ι))
    (fun _ q => .leaf q)
    (fun _ ih p q => (leading p).bind fun op =>
      op.elim (.leaf q) (fun _ => (divMod q p).bind fun result => ih result.2 p))

private theorem gcdFuel_zero {ι : Type*} (p q : Coefficients ι) :
    gcdFuel 0 p q = .leaf q := rfl

private theorem gcdFuel_succ {ι : Type*} (fuel : ℕ) (p q : Coefficients ι) :
    gcdFuel (fuel + 1) p q = ((leading p).bind fun
      | none => .leaf q
      | some _ => (divMod q p).bind fun result => gcdFuel fuel result.2 p) := by
  apply congrArg (fun f => (leading p).bind f)
  funext op
  cases op <;> rfl

def gcd {ι : Type*} (p q : Coefficients ι) : SignTree ι (Coefficients ι) :=
  gcdFuel p.length p q

private theorem gcdFuel_correct {ι : Type*} (x : ι → ℝ) (fuel : ℕ) (p q : Coefficients ι)
    (hp : (specialize x p).degree < (fuel : WithBot ℕ)) :
    specialize x ((gcdFuel fuel p q).run x) = EuclideanDomain.gcd (specialize x p) (specialize x q) := by
  induction fuel generalizing p q with
  | zero =>
    have hz : specialize x p = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn, Nat.cast_zero] at hp
      exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _))) hp
    simp [gcdFuel_zero, hz]
  | succ fuel ih =>
    have hlead := leading_correct x p
    simp only [gcdFuel_succ, SignTree.run_bind]
    cases h : (leading p).run x with
    | none =>
      rw [h] at hlead
      simp [hlead]
    | some pair =>
      obtain ⟨n, a⟩ := pair
      rw [h] at hlead
      dsimp only at hlead ⊢
      have hnz : specialize x p ≠ 0 := by
        intro hz
        simp [hz] at hlead
      rw [SignTree.run_bind]
      let r := ((divMod q p).run x).2
      have hr := (divMod_correct x q p).2
      change specialize x r = specialize x q % specialize x p at hr
      have hbound : (specialize x r).degree < (fuel : WithBot ℕ) := by
        rw [hlead.1] at hp
        have hn : n < fuel + 1 := WithBot.coe_lt_coe.mp hp
        have hlt := EuclideanDomain.mod_lt (specialize x q) hnz
        change (specialize x q % specialize x p).degree < (specialize x p).degree at hlt
        rw [← hr, hlead.1] at hlt
        exact hlt.trans_le (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn))
      change specialize x ((gcdFuel fuel r p).run x) = _
      rw [ih r p hbound, hr, ← EuclideanDomain.gcd_val]

theorem gcd_correct {ι : Type*} (x : ι → ℝ) (p q : Coefficients ι) :
    specialize x ((gcd p q).run x) = EuclideanDomain.gcd (specialize x p) (specialize x q) :=
  gcdFuel_correct x p.length p q (degree_specialize_lt_length x p)

def makeMonic {ι : Type*} (p : Coefficients ι) : SignTree ι (Coefficients ι) :=
  (leading p).bind (fun o => o.elim (SignTree.leaf []) (fun z => SignTree.leaf (scale (z.2)⁻¹ p)))

theorem makeMonic_correct {ι : Type*} (x : ι → ℝ) (p : Coefficients ι) :
    specialize x ((makeMonic p).run x) = normalize (specialize x p) := by
  have hl := leading_correct x p
  simp only [makeMonic, SignTree.run_bind]
  cases h : (leading p).run x with
  | none =>
    rw [h] at hl
    simp [hl]
  | some pair =>
    obtain ⟨n, c⟩ := pair
    rw [h] at hl
    dsimp only at hl ⊢
    have hpn : specialize x p ≠ 0 := by
      intro hz
      simp [hz] at hl
    have hcn : c.eval x ≠ 0 := hl.2 ▸ leadingCoeff_ne_zero.mpr hpn
    simp only [Option.elim_some, Prod.snd]
    rw [SignTree.run_leaf, specialize_scale]
    change C (c.eval x)⁻¹ * specialize x p = normalize (specialize x p)
    have hm : (C (c.eval x)⁻¹ * specialize x p).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hl.2, inv_mul_cancel₀ hcn]
    nth_rw 1 [← hm.normalize_eq_self, normalize_mul]
    rw [normalize_eq_one.mpr ((isUnit_iff_ne_zero.mpr (inv_ne_zero hcn)).map C), one_mul]

end

#print axioms MAIS.ParametricPolynomials.leading_correct
#print axioms MAIS.ParametricPolynomials.divMod_correct
#print axioms MAIS.ParametricPolynomials.gcd_correct
#print axioms MAIS.ParametricPolynomials.makeMonic_correct

end MAIS.ParametricPolynomials
