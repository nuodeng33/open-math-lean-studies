import SecondFiniteScaleLift
import SecondFiniteLowProgram
import SecondActualDualRows
import NormalB.Labels

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {D E:Type} [CommRing D] [CommRing E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

/-- Original seven lower rows, in their literal order. -/
def finiteLowDegree : Fin 7→ℕ:=![11,10,9,7,6,5,3]

/-- Original low inputs a,b,d,f,g,t,c,s,r and independent e=xh. -/
def finiteLowFieldColor : Fin 10→ℕ:=![10,9,8,6,5,0,0,2,1,3]

def finiteLowFieldValues {R:Type} (w:RowInput R) (e:R):Fin 10→R:=
  ![w.a,w.b,w.d,w.f,w.g,w.t,w.c,w.s,w.r,e]

def finiteLowRowMonomial (u:Fin 10→D):RowInput (DualNumber D[X]) where
  a:=finiteScaleMonomial 10 (u 0)
  b:=finiteScaleMonomial 9 (u 1)
  d:=finiteScaleMonomial 8 (u 2)
  f:=finiteScaleMonomial 6 (u 3)
  g:=finiteScaleMonomial 5 (u 4)
  x:=0
  t:=finiteScaleMonomial 0 (u 5)
  u:=0
  c:=finiteScaleMonomial 0 (u 6)
  s:=finiteScaleMonomial 2 (u 7)
  r:=finiteScaleMonomial 1 (u 8)

def finiteLowRowJet (u:Fin 10→E):RowInput (DualNumber (DualNumber E)) where
  a:=finiteJetMonomial 10 (u 0)
  b:=finiteJetMonomial 9 (u 1)
  d:=finiteJetMonomial 8 (u 2)
  f:=finiteJetMonomial 6 (u 3)
  g:=finiteJetMonomial 5 (u 4)
  x:=0
  t:=finiteJetMonomial 0 (u 5)
  u:=0
  c:=finiteJetMonomial 0 (u 6)
  s:=finiteJetMonomial 2 (u 7)
  r:=finiteJetMonomial 1 (u 8)

/-- Literal original target has the formal scale grade, with no new
parameters at degrees 31 or 32. -/
theorem finiteScaleTarget_good (y:Fin 31→D):
    (finiteScaleGrade (D:=D)).Good (NormalB.target (fun j=>finiteScaleMonomial j.val (y j))):=by
  let g:=finiteScaleGrade (D:=D)
  intro j
  by_cases hj:j<31
  · let k:Fin 31:=⟨j,hj⟩
    have he:(NormalB.target (fun l=>finiteScaleMonomial l.val (y l))).coeff j=
        finiteScaleMonomial j (y k):=by
      let x:NormalB.Labels (DualNumber D[X]):=fun l=>finiteScaleMonomial l.val (y l)
      have hs:(NormalB.series x).coeff j=x k:=NormalB.series_get x k
      have hn:¬j=32:=by omega
      exact (show (NormalB.target x).coeff j=x k by
        rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right hn,zero_add,hs])
    rw [he]
    exact finiteScaleMonomial_good j (y k)
  · rw [NormalB.target,coeff_add,coeff_X_pow,NormalB.series_high _ (by omega:31≤j),add_zero]
    by_cases h:j=32
    · subst j;rw [ite_eq_left rfl]
      exact g.period (by decide) g.one
    · rw [ite_eq_right h]
      exact g.zero j

/-- Abstract pointwise target map transport avoids unfolding the literal
31-coordinate target at a nested dual-number coefficient ring. -/
private theorem finiteTarget_map_of_pointwise {R S:Type} [CommRing R] [CommRing S]
    (f:R→+*S) (a:NormalB.Labels R) (b:NormalB.Labels S) (h:∀ j,f (a j)=b j):
    (NormalB.target a).map f=NormalB.target b:=by
  rw [NormalB.target_map]
  exact congrArg NormalB.target (funext h)

/-- Target jet and row jet are exactly the literal homogeneous residue
monomials, including every original variable. -/
theorem finiteScaleTarget_jet (ρ:D→+*E) (y:Fin 31→D):
    (NormalB.target (fun j=>finiteScaleMonomial j.val (y j))).map (finiteDualScaleMap (finiteScaleJet ρ) 1)=
      NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j))):=
  @finiteTarget_map_of_pointwise (DualNumber D[X]) (DualNumber (DualNumber E))
    (inferInstanceAs (CommRing (DualNumber D[X])))
    (inferInstanceAs (CommRing (DualNumber (DualNumber E))))
    (finiteDualScaleMap (finiteScaleJet ρ) 1)
    (fun j=>finiteScaleMonomial j.val (y j))
    (fun j=>finiteJetMonomial j.val (ρ (y j)))
    (fun j=>finiteScaleMonomial_jet ρ j.val (y j))

theorem finiteLowRow_jet (ρ:D→+*E) (u:Fin 10→D):
    mapRowInput (finiteDualScaleMap (finiteScaleJet ρ) 1) (finiteLowRowMonomial u)=finiteLowRowJet (ρ∘u):=by
  apply rowInput_ext <;> first | exact finiteScaleMonomial_jet ρ _ _ | exact map_zero _

theorem finiteLowRow_actual_map {K:Type} [CommRing K] (φ:DualNumber D[X]→+*K)
    (w:RowInput K) (e:K) (u:Fin 10→D)
    (hu:∀ j,φ (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues w e j):
    mapRowInput φ (finiteLowRowMonomial u)={w with x:=0,u:=0}:=by
  apply rowInput_ext
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact hu 3
  · exact hu 4
  · exact map_zero _
  · exact hu 5
  · exact map_zero _
  · exact hu 6
  · exact hu 7
  · exact hu 8

omit [CommRing D] [CommRing E] in
theorem finiteLowProgram_forget_xu {R:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    (Y:R[X]) (w:RowInput R) (e:R):finiteLowProgram Y {w with x:=0,u:=0} e=finiteLowProgram Y w e:=by
  rfl

#print axioms finiteScaleTarget_good
#print axioms finiteScaleTarget_jet
#print axioms finiteLowRow_jet
#print axioms finiteLowRow_actual_map
#print axioms finiteLowProgram_forget_xu
end
end MultiplicationBudget.BReflection.Semilinear
