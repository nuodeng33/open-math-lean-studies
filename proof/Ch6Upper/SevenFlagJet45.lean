module
public import Ch6Upper.SevenFlagJetBasic45
public import Ch6Upper.GenericFiniteFibers
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace MF25.SevenFlag
open MvPolynomial Matrix
attribute [local irreducible] flag44Parts flag44Values
set_option maxHeartbeats 1000000

noncomputable def flag44Formal (i : Fin 45) : MvPolynomial (Fin 45) ℝ := flag44Values MvPolynomial.X i

noncomputable def flag44FormalLambda : MvPolynomial (Fin 45) ℝ := flag44Lambda MvPolynomial.X

def flag44JacInt (x : Fin 45 → ℤ) : Matrix (Fin 45) (Fin 45) ℤ :=
  Matrix.of fun i j => (flag44Values (flagJetInput x j) i).der

def flag44JacMod (x : Fin 45 → ℤ) : Matrix (Fin 45) (Fin 45) (ZMod 101) :=
  Matrix.of fun i j => (flag44Values (flagJetInput (fun k => (x k : ZMod 101)) j) i).der

/-- The same generic circuit interpreter is used at a real formal polynomial
and an integer-valued jet; both scalar evaluation and formal partial derivative
are propagated exactly. -/
def flagRealJetRel (x : Fin 45 → ℤ) (j : Fin 45)
    (p : MvPolynomial (Fin 45) ℝ) (a : FlagJet ℤ) : Prop :=
  eval (fun i => (x i : ℝ)) p = (a.val : ℝ) ∧
  eval (fun i => (x i : ℝ)) (pderiv j p) = (a.der : ℝ)

private theorem flagRealJetRel_zero (x : Fin 45 → ℤ) (j : Fin 45) : flagRealJetRel x j 0 0 := by
  change eval (fun i=> (x i:ℝ)) (0 : MvPolynomial (Fin 45) ℝ)=((0:ℤ):ℝ) ∧
    eval (fun i=> (x i:ℝ)) (pderiv j 0)=((0:ℤ):ℝ)
  simp
private theorem flagRealJetRel_one (x : Fin 45 → ℤ) (j : Fin 45) : flagRealJetRel x j 1 1 := by
  change eval (fun i=> (x i:ℝ)) (1 : MvPolynomial (Fin 45) ℝ)=((1:ℤ):ℝ) ∧
    eval (fun i=> (x i:ℝ)) (pderiv j 1)=((0:ℤ):ℝ)
  simp
private theorem flagRealJetRel_neg_one (x : Fin 45 → ℤ) (j : Fin 45) : flagRealJetRel x j (-1) (-1) := by
  change eval (fun i=> (x i:ℝ)) (-1 : MvPolynomial (Fin 45) ℝ)=((-1:ℤ):ℝ) ∧
    eval (fun i=> (x i:ℝ)) (pderiv j (-1))=((0:ℤ):ℝ)
  simp
private theorem flagRealJetRel_add (x : Fin 45 → ℤ) (j : Fin 45)
    {p q : MvPolynomial (Fin 45) ℝ} {a b : FlagJet ℤ}
    (hp : flagRealJetRel x j p a) (hq : flagRealJetRel x j q b) :
    flagRealJetRel x j (p+q) (a+b) := by
  obtain ⟨hpv,hpd⟩ := hp
  obtain ⟨hqv,hqd⟩ := hq
  constructor
  · change eval (fun i => (x i:ℝ)) (p+q) = ((a.val+b.val:ℤ):ℝ)
    rw [map_add,hpv,hqv,Int.cast_add]
  · change eval (fun i => (x i:ℝ)) (pderiv j (p+q)) = ((a.der+b.der:ℤ):ℝ)
    rw [map_add,map_add,hpd,hqd,Int.cast_add]
private theorem flagRealJetRel_mul (x : Fin 45 → ℤ) (j : Fin 45)
    {p q : MvPolynomial (Fin 45) ℝ} {a b : FlagJet ℤ}
    (hp : flagRealJetRel x j p a) (hq : flagRealJetRel x j q b) :
    flagRealJetRel x j (p*q) (a*b) := by
  obtain ⟨hpv,hpd⟩ := hp
  obtain ⟨hqv,hqd⟩ := hq
  constructor
  · change eval (fun i => (x i:ℝ)) (p*q) = ((a.val*b.val:ℤ):ℝ)
    rw [map_mul,hpv,hqv,Int.cast_mul]
  · change eval (fun i => (x i:ℝ)) (pderiv j (p*q)) = ((a.der*b.val+a.val*b.der:ℤ):ℝ)
    rw [pderiv_mul,map_add,map_mul,map_mul,hpd,hqv,hpv,hqd,Int.cast_add,Int.cast_mul,Int.cast_mul]
private theorem flagRealJetRel_input (x : Fin 45 → ℤ) (j i : Fin 45) :
    flagRealJetRel x j (MvPolynomial.X i) (flagJetInput x j i) := by
  constructor
  · simp [flagJetInput]
  · by_cases h : i=j
    · subst i
      simp [flagJetInput]
    · simp [flagJetInput,pderiv_X_of_ne h,h]

theorem flag44_real_jac_entry (x : Fin 45 → ℤ) (i j : Fin 45) :
    eval (fun k => (x k:ℝ)) ((Ch6Upper.GenericFiniteFibers.jacobianMatrix flag44Formal) i j) =
      (flag44JacInt x i j : ℝ) :=
  (flag44Values_rel (flagRealJetRel x j) (flagRealJetRel_zero x j)
    (flagRealJetRel_one x j) (flagRealJetRel_neg_one x j)
    (fun {_ _ _ _} => flagRealJetRel_add x j) (fun {_ _ _ _} => flagRealJetRel_mul x j)
    MvPolynomial.X (flagJetInput x j) (flagRealJetRel_input x j) i).2

theorem flag44_int_mod_entry (x : Fin 45 → ℤ) (i j : Fin 45) :
    (flag44JacInt x i j : ZMod 101) = flag44JacMod x i j := by
  let φ := Int.castRingHom (ZMod 101)
  let P := fun (a : FlagJet ℤ) (b : FlagJet (ZMod 101)) => FlagJet.cast φ a = b
  have h0 : P 0 0 := FlagJet.cast_zero φ
  have h1 : P 1 1 := FlagJet.cast_one φ
  have hn : P (-1) (-1) := by unfold P; rw [FlagJet.cast_neg,FlagJet.cast_one]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [FlagJet.cast_add,h1,h2]
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [FlagJet.cast_mul,h1,h2]
  have hi : ∀ k, P (flagJetInput x j k) (flagJetInput (fun k => (x k : ZMod 101)) j k) := by
    intro k
    unfold P FlagJet.cast flagJetInput
    by_cases h : k=j <;> simp [h,φ]
  have h := flag44Values_rel P h0 h1 hn ha hm (flagJetInput x j)
    (flagJetInput (fun k => (x k : ZMod 101)) j) hi i
  change FlagJet.cast φ (flag44Values (flagJetInput x j) i) =
    flag44Values (flagJetInput (fun k => (x k : ZMod 101)) j) i at h
  exact congrArg FlagJet.der h

/-- A checked modular determinant cannot be zero for the actual real chart. -/
theorem flag44_real_jac_nonzero (x : Fin 45 → ℤ) (hmod : (flag44JacMod x).det ≠ 0) :
    eval (fun k => (x k:ℝ)) (Ch6Upper.GenericFiniteFibers.jacobianMatrix flag44Formal).det ≠ 0 := by
  have hm : (flag44JacInt x).map (Int.castRingHom (ZMod 101)) = flag44JacMod x := by
    ext i j
    exact flag44_int_mod_entry x i j
  have hInt : (flag44JacInt x).det ≠ 0 := by
    intro h
    apply hmod
    rw [←hm]
    change ((Int.castRingHom (ZMod 101)).mapMatrix (flag44JacInt x)).det = 0
    rw [←(Int.castRingHom (ZMod 101)).map_det,h,map_zero]
  have hr : (Ch6Upper.GenericFiniteFibers.jacobianMatrix flag44Formal).map
      (eval (fun k => (x k:ℝ))) = (flag44JacInt x).map (Int.castRingHom ℝ) := by
    ext i j
    exact flag44_real_jac_entry x i j
  rw [(eval (fun k => (x k:ℝ))).map_det]
  change ((Ch6Upper.GenericFiniteFibers.jacobianMatrix flag44Formal).map (eval (fun k => (x k:ℝ)))).det ≠ 0
  rw [hr]
  change ((Int.castRingHom ℝ).mapMatrix (flag44JacInt x)).det ≠ 0
  rw [←(Int.castRingHom ℝ).map_det]
  exact Int.cast_ne_zero.mpr hInt

#print axioms flag44_real_jac_entry
#print axioms flag44_int_mod_entry
#print axioms flag44_real_jac_nonzero
end MF25.SevenFlag
