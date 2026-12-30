import KSFullRawDescendCocone

namespace KSContractSlot
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSProductOpen (values drop word level)
open KSStem (coefficient)
open KSPin (const evaluate)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

abbrev Test (l : Fin 6) (q : V) (N : KSSite.Sheaves) :=
  fibre l q N →ₛₗ[evaluate q] ℂ

variable (a : Test l q N)

def contract (x : fibre k p M) (y : fibre l q N) : fibre k p M :=
  const p (a y) • x

theorem addFirst (x x' : fibre k p M) (y : fibre l q N) :
    contract a (x+x') y=contract a x y+contract a x' y :=
  smul_add _ _ _

theorem addSecond (x : fibre k p M) (y y' : fibre l q N) :
    contract a x (y+y')=contract a x y+contract a x y' := by
  rw [contract,map_add,map_add,add_smul]
  rfl

theorem scaleFirst (x : fibre k p M) (y : fibre l q N) (r : KSPin.R p) :
    contract a (r • x) y=r • contract a x y :=
  smul_comm _ _ _

theorem scaleSecond (x : fibre k p M) (y : fibre l q N) (r : KSPin.R q) :
    contract a x (r • y)=const p (evaluate q r) • contract a x y := by
  rw [contract,map_smulₛₗ,smul_eq_mul,map_mul,mul_smul]
  rfl

theorem returned (x : fibre k p M) (y : fibre l q N) (h : a y=1) :
    contract a x y=x := by
  rw [contract,h,map_one,one_smul]

end
end KSContractSlot