import ParityChartJet
import ParityChartRowDeriv

/-! # Exact polynomial/analytic factor of the actual frozen physical update. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def bendWeight (σ r : ℝ) (U : Hidden3) (i : Site) :=
  weight eps i * g U i * bend (label i*(σ*r*g U i))

def bendVector (m : Choice) (σ r : ℝ) (U : Hidden3) : Hidden3 :=
  (∑ i ∈ pattern m, bendWeight σ r U i,
   ∑ i ∈ pattern m, bendWeight σ r U i*(p i:ℝ),
   ∑ i ∈ pattern m, bendWeight σ r U i*(c i:ℝ))

def baseForce (m : Choice) : Hidden3 := force m 1 0 0

theorem force_eq_base_sub (m : Choice) (σ r : ℝ) (U : Hidden3) :
    force m σ r U = baseForce m - (σ*r) • bendVector m σ r U := by
  have he (i : Site) : forceTerm σ r U i =
      weight eps i*label i/2 - (σ*r)*bendWeight σ r U i := by
    rw [forceTerm,bendWeight,show decay (label i*(σ*r*g U i)) =
      1/2 - label i*(σ*r*g U i)*bend (label i*(σ*r*g U i)) by rw [bend_eq]; ring]
    linear_combination -weight eps i*σ*r*g U i*bend (label i*(σ*r*g U i))*label_sq i
  rw [baseForce,original_force]
  unfold force bendVector baseSum
  simp only [Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,he]
  apply Prod.ext
  · simp only [mul_sum,←sum_sub_distrib,mul_one]
  · apply Prod.ext <;> simp only [mul_sum,←sum_sub_distrib] <;>
      apply sum_congr rfl <;> intro i _ <;> ring

set_option maxRecDepth 4096 in
theorem frozenRow_components (η σ r : ℝ) (m : Choice) (U : Hidden3) :
    frozenRow η (pattern m) (σ*r,U) =
      (σ*r+η*(baseSum m (fun i => g U i)-σ*r*nonlinear m σ r U),
       U + (η*(σ*r)) • force m σ r U) := by
  have hf : Frozen.F η (pattern m) =
      Chamber.extension x label (weight eps) η (Frozen.K (pattern m)) := rfl
  have hm (i : Site) (hi : i ∈ pattern m) :
      Chamber.margin x label (Frozen.K (pattern m)) i (rowEq.symm (σ*r,U)) =
        label i * (σ*r*g U i) := by
    rw [Chamber.margin,Fin.sum_univ_one,if_pos (show i ∈ Frozen.K (pattern m) 0 from hi)]
    rfl
  have hw (i : Site) (hi : i ∈ pattern m) :
      weight eps i * MAIS.Smooth.residual
        (Chamber.margin x label (Frozen.K (pattern m)) i (rowEq.symm (σ*r,U))) * label i =
        forceTerm σ r U i := by
    rw [hm i hi,forceTerm,decay,MAIS.Smooth.residual]
    ring
  unfold frozenRow
  simp only [Function.comp_apply,rowEq_apply]
  have hun (S : State) : unpack S = S 0 := rfl
  have h0 (j : Fin 1) : rowEq.symm (σ*r,U) j = (σ*r,U) := rfl
  rw [hun,hf]
  have hext := Chamber.extension_formula x label (weight eps) η (Frozen.K (pattern m))
    (rowEq.symm (σ*r,U)) 0
  simp only [h0] at hext
  rw [hext]
  dsimp only [Frozen.K]
  have hg (i : Site) : gate U (Mixed.x i) = g U i := rfl
  have hp (i : Site) : (Mixed.x i).1 = (p i:ℝ) := rfl
  have hc (i : Site) : (Mixed.x i).2 = (c i:ℝ) := rfl
  simp only [hg,hp,hc]
  rw [sum_congr rfl (fun i hi => congrArg (· * g U i) (hw i hi)),
    sum_congr rfl hw, sum_congr rfl (fun i hi => congrArg (· * (p i:ℝ)) (hw i hi)),
    sum_congr rfl (fun i hi => congrArg (· * (c i:ℝ)) (hw i hi)),
    projected]
  rfl

#print axioms force_eq_base_sub
#print axioms frozenRow_components


end MAIS.CoinLine.ParityChart
