module
public import Ch6Upper.SevenFlagJetBasic45
public import Mathlib.Data.List.GetD

@[expose] public section
namespace MF25.SevenFlag

/-- Pure bounded natural residue arithmetic for the actual rank witness.
Its interpretation in ZMod 101 is proved, so the numeric evaluator is untrusted. -/
structure FlagResidue where
  val : Nat
  deriving DecidableEq
instance : Zero FlagResidue := ⟨⟨0⟩⟩
instance : One FlagResidue := ⟨⟨1⟩⟩
instance : Add FlagResidue := ⟨fun a b => ⟨(a.val+b.val)%101⟩⟩
instance : Mul FlagResidue := ⟨fun a b => ⟨(a.val*b.val)%101⟩⟩
instance : Neg FlagResidue := ⟨fun a => ⟨(101-a.val%101)%101⟩⟩

def FlagResidue.toZMod (a : FlagResidue) : ZMod 101 := a.val

def FlagResidue.ofInt (x : ℤ) : FlagResidue := ⟨(x % 101).toNat⟩

@[simp] theorem FlagResidue.cast_zero : FlagResidue.toZMod 0 = 0 := rfl
@[simp] theorem FlagResidue.cast_one : FlagResidue.toZMod 1 = 1 := rfl
@[simp] theorem FlagResidue.cast_add (a b : FlagResidue) :
    FlagResidue.toZMod (a+b) = FlagResidue.toZMod a + FlagResidue.toZMod b := by
  change (((a.val+b.val)%101 : Nat) : ZMod 101) = (a.val : ZMod 101)+(b.val : ZMod 101)
  rw [ZMod.natCast_mod,Nat.cast_add]
@[simp] theorem FlagResidue.cast_mul (a b : FlagResidue) :
    FlagResidue.toZMod (a*b) = FlagResidue.toZMod a * FlagResidue.toZMod b := by
  change (((a.val*b.val)%101 : Nat) : ZMod 101) = (a.val : ZMod 101)*(b.val : ZMod 101)
  rw [ZMod.natCast_mod,Nat.cast_mul]
@[simp] theorem FlagResidue.cast_neg (a : FlagResidue) :
    FlagResidue.toZMod (-a) = -FlagResidue.toZMod a := by
  change (((101-a.val%101)%101 : Nat) : ZMod 101) = -(a.val : ZMod 101)
  rw [ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt a.val (by decide : 0<101)).le,ZMod.natCast_mod]
  rw [ZMod.natCast_self 101, zero_sub]
@[simp] theorem FlagResidue.cast_ofInt (x : ℤ) : FlagResidue.toZMod (FlagResidue.ofInt x) = (x : ZMod 101) := by
  change ((x % 101).toNat : ZMod 101) = (x : ZMod 101)
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact ZMod.intCast_mod x 101

def flagJetResidueCast (a : FlagJet FlagResidue) : FlagJet (ZMod 101) := ⟨a.val.toZMod,a.der.toZMod⟩

private theorem flagJetResidueCast_zero : flagJetResidueCast 0 = 0 := rfl
private theorem flagJetResidueCast_one : flagJetResidueCast 1 = 1 := rfl
private theorem flagJetResidueCast_neg (a : FlagJet FlagResidue) :
    flagJetResidueCast (-a) = -flagJetResidueCast a := by
  change (⟨(-a.val).toZMod,(-a.der).toZMod⟩ : FlagJet (ZMod 101)) = ⟨-a.val.toZMod,-a.der.toZMod⟩
  simp only [FlagResidue.cast_neg]
private theorem flagJetResidueCast_add (a b : FlagJet FlagResidue) :
    flagJetResidueCast (a+b) = flagJetResidueCast a+flagJetResidueCast b := by
  change (⟨(a.val+b.val).toZMod,(a.der+b.der).toZMod⟩ : FlagJet (ZMod 101)) =
    ⟨a.val.toZMod+b.val.toZMod,a.der.toZMod+b.der.toZMod⟩
  simp only [FlagResidue.cast_add]
private theorem flagJetResidueCast_mul (a b : FlagJet FlagResidue) :
    flagJetResidueCast (a*b) = flagJetResidueCast a*flagJetResidueCast b := by
  change (⟨(a.val*b.val).toZMod,(a.der*b.val+a.val*b.der).toZMod⟩ : FlagJet (ZMod 101)) =
    ⟨a.val.toZMod*b.val.toZMod,a.der.toZMod*b.val.toZMod+a.val.toZMod*b.der.toZMod⟩
  simp only [FlagResidue.cast_add,FlagResidue.cast_mul]

private theorem flag44Residue_rel (x : Fin 45 → ℤ) (j i : Fin 45) :
    flagJetResidueCast (flag44Values (flagJetInput (fun k => FlagResidue.ofInt (x k)) j) i) =
      flag44Values (flagJetInput (fun k => (x k:ZMod 101)) j) i := by
  let P := fun (a : FlagJet FlagResidue) (b : FlagJet (ZMod 101)) => flagJetResidueCast a = b
  have h0 : P 0 0 := flagJetResidueCast_zero
  have h1 : P 1 1 := flagJetResidueCast_one
  have hn : P (-1) (-1) := by unfold P; rw [flagJetResidueCast_neg,flagJetResidueCast_one]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [flagJetResidueCast_add,h1,h2]
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [flagJetResidueCast_mul,h1,h2]
  have hi : ∀ k, P (flagJetInput (fun k => FlagResidue.ofInt (x k)) j k)
      (flagJetInput (fun k => (x k:ZMod 101)) j k) := by
    intro k
    unfold P flagJetResidueCast flagJetInput
    by_cases h : k=j <;> simp [h]
  exact flag44Values_rel P h0 h1 hn ha hm _ _ hi i

/-- One full computed directional derivative column, retaining the literal
first 45 coefficients rather than re-evaluating for each coefficient. -/
def flag44ColumnCalc (x : Fin 45 → ℤ) (j : Fin 45) : List Nat :=
  ((flag44Parts (flagJetInput (fun k => FlagResidue.ofInt (x k)) j)).1.take 45).map
    (fun a => a.der.val)

attribute [local irreducible] flag44Parts flag44Values in
theorem flag44ColumnCalc_sound (x : Fin 45 → ℤ) (i j : Fin 45) :
    ((flag44ColumnCalc x j).getD i.val 0 : ZMod 101) =
      (flag44Values (flagJetInput (fun k => (x k:ZMod 101)) j) i).der := by
  have h := congrArg FlagJet.der (flag44Residue_rel x j i)
  unfold flag44ColumnCalc
  change (((List.map (fun a : FlagJet FlagResidue => a.der.val)
    ((flag44Parts (flagJetInput (fun k => FlagResidue.ofInt (x k)) j)).1.take 45)).getD i.val
      ((0 : FlagJet FlagResidue).der.val)) : ZMod 101) = _
  rw [List.getD_map]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
  unfold flag44Values at h ⊢
  simpa only [flagJetResidueCast, FlagResidue.toZMod] using h

#print axioms flag44ColumnCalc_sound
end MF25.SevenFlag
