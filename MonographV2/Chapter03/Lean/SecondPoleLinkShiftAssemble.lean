import SecondPoleLinkShiftFold
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- Linear expressions in evaluated rows, with coordinate-dependent
coefficients. Normalization never makes an assumption on the labels. -/
inductive DispRecipe where
  | var (j : ℕ)
  | row (p : RP)
  | add (a b : DispRecipe)
  | sub (a b : DispRecipe)
  | scale (c : ℚ) (a : DispRecipe)
  | times (j : ℕ) (a : DispRecipe)

namespace DispRecipe

def list : DispRecipe→RP
  | .var j => secondChartVar j
  | .row p => p
  | .add a b => mergeRat a.list b.list
  | .sub a b => mergeRat a.list (negRat b.list)
  | .scale c a => scaleRat c a.list
  | .times j a => mulRat (secondChartVar j) a.list

def valid : DispRecipe→Bool
  | .var j => decide (j<41)
  | .row _ => true
  | .add a b | .sub a b => a.valid && b.valid
  | .scale _ a => a.valid
  | .times j a => decide (j<41) && a.valid &&
      expsLeR 41 1 (secondChartVar j) && expsLeR 41 12 a.list

def value (x : ℕ→E) : DispRecipe→E
  | .var j => x j
  | .row p => evalR 41 x p
  | .add a b => value x a+value x b
  | .sub a b => value x a-value x b
  | .scale c a => algebraMap ℚ E c*value x a
  | .times j a => x j*value x a

theorem sound (x : ℕ→E) : ∀ t : DispRecipe, t.valid=true→evalR 41 x t.list=value x t
  | .var j,h => secondChartVar_eval 41 j (of_decide_eq_true h) x
  | .row _,_ => rfl
  | .add a b,h => by
    simp only [valid,Bool.and_eq_true] at h
    rw [list,evalR_merge,sound x a h.1,sound x b h.2,value]
  | .sub a b,h => by
    simp only [valid,Bool.and_eq_true] at h
    rw [list,evalR_merge,evalR_neg,sound x a h.1,sound x b h.2,value,sub_eq_add_neg]
  | .scale c a,h => by
    rw [list,evalR_scale,sound x a h,value]
  | .times j a,h => by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj,ha⟩,h1⟩,h2⟩ := h
    rw [list,evalR_mul 41 x (d1:=1) (d2:=12) (by decide) _ _ h1 h2,
      secondChartVar_eval 41 j hj x,sound x a ha,value]

theorem check (x : ℕ→E) (p : RP) (t : DispRecipe) (h : t.valid=true) (e : t.list=p) :
    evalR 41 x p=value x t := e ▸ sound x t h

end DispRecipe

#print axioms DispRecipe
#print axioms DispRecipe.list
#print axioms DispRecipe.valid
#print axioms DispRecipe.value
#print axioms DispRecipe.sound
#print axioms DispRecipe.check
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
