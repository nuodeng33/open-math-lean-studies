import SecondPoleLinkJetMath
import SecondFiniteBiJetProjectedRows
import SecondFiniteChartPacked044

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetFormula (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

/-- The table is the quotient, second quotient, or remainder of
the same checked monic division at the section with x=0. -/
def jetExprAt (table : List RP) (i : ℕ) : SecondBiExpr := .lit (table.getD i [])

def jetExprX : SecondBiExpr := .lit [(64^4,1)]
def jetExprD : SecondBiExpr := .lit [(64^6,1)]
def jetExprEighth : SecondBiExpr := .lit [(0,1/8)]

local instance : Add SecondBiExpr := ⟨SecondBiExpr.add⟩
local instance : Sub SecondBiExpr := ⟨SecondBiExpr.sub⟩
local instance : Mul SecondBiExpr := ⟨SecondBiExpr.mul⟩

def jetExprA : SecondBiExpr :=
  jetEvalA (jetExprAt biDirectDiv017Q) (jetExprAt biDirectDiv017H)
    (jetExprAt biDirectDiv017R) jetExprX jetExprD

def jetExprB : SecondBiExpr :=
  jetEvalB (jetExprAt biDirectDiv017Q) (jetExprAt biDirectDiv017H)
    (jetExprAt biDirectDiv017R) jetExprX jetExprD

def jetExprC : SecondBiExpr :=
  jetEvalC (jetExprAt biDirectDiv017Q) (jetExprAt biDirectDiv017H)
    (jetExprAt biDirectDiv017R) jetExprX jetExprD jetExprEighth

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

omit [Nontrivial R] in
theorem jet_expr_variables (x : ℕ → R) :
    secondBiExprEval x jetExprX=x 4 ∧ secondBiExprEval x jetExprD=x 6 ∧
    secondBiExprEval x jetExprEighth=algebraMap ℚ R (1/8) := by
  refine ⟨?_,?_,?_⟩
  · change algebraMap ℚ R 1*((x 0)^0*((x 1)^0*((x 2)^0*((x 3)^0*((x 4)^1*(evalMKey x 40 5 0))))))+0=x 4
    simp only [map_one,pow_zero,pow_one,evalMKey_zero,mul_one,one_mul,add_zero]
  · change algebraMap ℚ R 1*((x 0)^0*((x 1)^0*((x 2)^0*((x 3)^0*((x 4)^0*((x 5)^0*((x 6)^1*(evalMKey x 38 7 0))))))))+0=x 6
    simp only [map_one,pow_zero,pow_one,evalMKey_zero,mul_one,one_mul,add_zero]
  change algebraMap ℚ R (1/8)*evalMKey x 45 0 0+0=algebraMap ℚ R (1/8)
  rw [evalMKey_zero,mul_one,add_zero]

omit [Nontrivial R] in
theorem jet_expr_slot (x : ℕ → R) (t : List RP) :
    secondBiExprEval x ∘ jetExprAt t=(slotPoly (biEvalSlotTable x t)).coeff := by
  funext j
  change secondBiExprEval x (jetExprAt t j)=(slotPoly (biEvalSlotTable x t)).coeff j
  rw [slotPoly_coeff,jetExprAt,secondBiExprEval,biEvalSlotTable]
  induction t generalizing j with
  | nil => rfl
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

omit [Nontrivial R] in
theorem jet_expr_lift (x : ℕ → R) (v w l : ℕ→SecondBiExpr) (a b h : SecondBiExpr) :
    let e := secondBiExprEval x
    e (jetEvalA v w l a b)=jetEvalA (e ∘ v) (e ∘ w) (e ∘ l) (e a) (e b) ∧
    e (jetEvalB v w l a b)=jetEvalB (e ∘ v) (e ∘ w) (e ∘ l) (e a) (e b) ∧
    e (jetEvalC v w l a b h)=jetEvalC (e ∘ v) (e ∘ w) (e ∘ l) (e a) (e b) (e h) :=
  ⟨rfl,rfl,rfl⟩

#print axioms jet_expr_lift

theorem jet_expr_actual (x : ℕ → R) (hx : (x 43)^2=0) (hy : (x 44)^2=0) :
    let Y := biActualY x
    let Z := sectionT Y (biActualInput x)
    let V := (vOf Y Z).coeff
    let W := (wOf Y Z).coeff
    let L := (lOf Y Z).coeff
    secondBiExprEval x jetExprA=jetEvalA V W L (x 4) (x 6) ∧
    secondBiExprEval x jetExprB=jetEvalB V W L (x 4) (x 6) ∧
    secondBiExprEval x jetExprC=jetEvalC V W L (x 4) (x 6) (algebraMap ℚ R (1/8)) := by
  obtain ⟨hx',hd',he⟩ := jet_expr_variables x
  dsimp only
  rw [(biActual_HighVP x hx hy).1,(biActual_HighWL x hx hy).1,(biActual_HighWL x hx hy).2,
    ←jet_expr_slot,←jet_expr_slot,←jet_expr_slot,←hx',←hd',←he]
  exact jet_expr_lift x (jetExprAt biDirectDiv017Q) (jetExprAt biDirectDiv017H)
    (jetExprAt biDirectDiv017R) jetExprX jetExprD jetExprEighth

variable {E : Type} [CommRing E] [Algebra ℚ E]

theorem jet_expr_select (x : ℕ → E) (c : ℕ) (e : SecondBiExpr) (p : RP)
    (hg : secondBiExprGood e=true)
    (he : finiteBiErase (finiteBiRetain 45 c (secondBiExprNorm e))=p)
    (hb : p.all (fun a=>a.1<64^41)=true) :
    finiteScalePick c (secondBiExprEval (finiteBiLabels x) e)=evalR 41 x p := by
  rw [secondBiExpr_sound _ (finiteBiLabels_first x) (finiteBiLabels_second x) e hg,
    finiteBi_evalR_selected,finiteBi_evalR_erase,he,finiteBi_evalR_reduce_n _ _ hb]

#print axioms jetExprAt
#print axioms jetExprX
#print axioms jetExprD
#print axioms jetExprEighth
#print axioms jetExprA
#print axioms jetExprB
#print axioms jetExprC
#print axioms jet_expr_variables
#print axioms jet_expr_slot
#print axioms jet_expr_actual
#print axioms jet_expr_select
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
