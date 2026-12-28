module
public import PencilJac.Atoms
public import StagesB.Scale

/-! Recover the literal circuit and both successive specializations.
The second projection is applied to the surviving first-order terms. -/
@[expose] public section
namespace MultiplicationBudget.PencilJac
open AffineB StagesB OrderedB Polynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 48000
variable {R : Type} [CommRing R] (x : Labels R)

theorem shape_octic : shape x cTerms = octic x := by
  simp only [cTerms,shape_append,shape_letter,shape_top,octic,lin4,lin2,pow_one,pow_zero,mul_one]
  ring

theorem shape_twelfth : shape x dTerms = twelfth x := by
  simp only [dTerms,shape_append,shape_letter,shape_top,twelfth,seventh,lin4,lin2,shape,word]
  simp
  ring

theorem shape_low (a b c d : Fin 31) :
    shape x (letter 1 a ++ letter 2 b ++ letter 4 c ++ letter 0 d) =
      lin4 (x a) (x b) (x c) + C (x d) := by
  simp only [shape_append,shape_letter,lin4,lin2,pow_one,pow_zero,mul_one]

theorem shape_physical : shape x circuit = F x := by
  simp only [circuit,shape_append,shape_combine,shape_twelfth,shape_octic,shape_letter,
    pow_zero,mul_one]
  rw [uTerms,vTerms,rTerms,shape_low,shape_low,shape_low]
  rfl

theorem valueF (i : Fin 31) : values (F x) i = value x (initialF i.val) := by
  rw [←shape_physical]
  exact shape_coeff x i.val circuit

theorem valueG (i : Fin 31) : G₀ x i = value x (initialG i.val) := by
  change ((values (F (lift src₁ x)) i).coeff _) = _
  rw [valueF]
  exact value_scaled x (fun j => sourceClass j % 2) (i.val % 2) (initialF i.val)

theorem valueH (i : Fin 31) : H x i = value x (initialH i.val) := by
  rw [H,valueG]
  exact value_scaled x (fun j => (sourceClass j / 2) % 2) ((i.val / 2) % 2) (initialG i.val)

#print axioms shape_physical
#print axioms valueF
#print axioms valueG
#print axioms valueH
end
end MultiplicationBudget.PencilJac
