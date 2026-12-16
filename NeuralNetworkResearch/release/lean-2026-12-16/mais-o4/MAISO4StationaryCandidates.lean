import MAISO4LocalProgram
import MAISO4MatrixStress
/-! # The actual finite candidate list consists of stationary values
Even at inactive rows and ties, a differentiable upper envelope supplies
the first-variation equations in the unrestricted parameter space. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open O4FirstCap Rank MeasureTheory SparseUniform
variable {S : ℝ}

theorem local_stationary (hS : 0 ≤ S) (hu : S ≤ 1)
    {W : Net n m} {b : X m} (h : IsLocalMin (cost S) (pack W b))
    {d e : Fin m → X m → ℝ} (hd : ∀ i, Continuous (d i)) (he : ∀ i, Continuous (e i))
    (U : ℝ → Net n m) (a : ℝ → X m)
    (hc : Filter.Tendsto (fun t => pack (U t) (a t)) (𝓝 0) (𝓝 (pack W b)))
    (hp : ∀ t i x, score (U t) (a t) i x = score W b i x + t*d i x + t^2*e i x) :
    ∑ i, first S W b i (d i) = 0 := by
  let B := ∑ i, first S W b i (d i)
  let D := ∑ i, quad S W b i (d i) (e i)
  let F := ∑ i, fourth S (e i)
  let f := fun t : ℝ => (2*t)*B + t^2*D + t^4*F
  have hm : IsLocalMin f 0 := by
    filter_upwards [hc.eventually h] with t ht
    change tiedRisk S W b ≤ tiedRisk S (U t) (a t) at ht
    rw [tied_total,tied_total] at ht
    have h1 := ht.trans (Finset.sum_le_sum fun i _ => row_envelope hS hu (hd i) (he i) t (hp t i))
    simp only [Finset.sum_add_distrib, ←Finset.mul_sum] at h1
    change f 0 ≤ f t
    unfold f B D F
    linarith
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' _
  have hf : HasDerivAt f (2*B) 0 := by
    simpa [f] using (((hid.const_mul 2).mul_const B).add ((hid.pow 2).mul_const D)).add
      ((hid.pow 4).mul_const F)
  change B = 0
  linarith [hm.hasDerivAt_eq_zero hf]

def stressEq (S : ℝ) (W : Net n m) (b : X m) : Prop :=
  W * (stress S W b + (stress S W b).transpose) = 0 ∧
    ∀ j, (∫ x, residue W b j x ∂inputLaw m S) = 0

theorem stress_at_local (hS : 0 ≤ S) (hu : S ≤ 1)
    {W : Net n m} {b : X m} (h : IsLocalMin (cost S) (pack W b)) : stressEq S W b := by
  constructor
  · ext r k
    have hstat : ∑ i, first S W b i (Rank.slope W r k i) = 0 := by
      refine local_stationary (e := fun i x => if i=k then x k else 0) hS hu h
        (fun i => ?_) (fun i => ?_) (kick W r k) (fun _ => b) ?_
        (fun t i x => kick_score W b r k i x t)
      · unfold Rank.slope; split_ifs <;> fun_prop
      · dsimp; split_ifs <;> fun_prop
      · apply tendsto_pi_nhds.mpr
        rintro (⟨p,q⟩|j)
        · have g : Continuous (fun t => kick W r k t p q) := by unfold kick; split_ifs <;> fun_prop
          have hh : ContinuousAt (fun t => kick W r k t p q) 0 := g.continuousAt
          simpa [ContinuousAt,pack,kick] using hh
        · exact tendsto_const_nhds
    simp only [first_row hS hu,Finset.sum_add_distrib] at hstat
    simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.zero_apply,
      mul_add,Finset.sum_add_distrib]
    simpa [add_comm] using hstat
  · intro j
    have hs : ∑ i, first S W b i (fun _ => if i=j then 1 else 0) = 0 := by
      refine local_stationary (e := fun _ _ => 0) hS hu h (fun _ => continuous_const)
        (fun _ => continuous_const) (fun _ => W) (fun t i => b i + t*(if i=j then 1 else 0)) ?_ ?_
      · apply tendsto_pi_nhds.mpr
        rintro (⟨p,q⟩|l)
        · exact tendsto_const_nhds
        · have hh : ContinuousAt (fun t : ℝ => b l + t*(if l=j then 1 else 0)) 0 := by fun_prop
          simpa [ContinuousAt,pack] using hh
      · intro t i x
        unfold score affineRow
        ring
    rw [Finset.sum_eq_single j] at hs
    · simpa [first] using hs
    · intro i _ hij
      simp [first,hij]
    · simp

theorem stationary_witness {z : ℝ} (hS : 0 ≤ S) (hu : S ≤ 1)
    (hz : z ∈ candidates n m S) :
    ∃ W : Net n m, ∃ b : X m, stressEq S W b ∧ tiedRisk S W b = z := by
  obtain ⟨u,hu',he⟩ := (candidates_iff n m hS hu z).mp hz
  have e : pack (matrix u) (bias u) = u := by funext i; cases i <;> rfl
  exact ⟨_,_,stress_at_local (W := matrix u) (b := bias u) hS hu (by rwa [e]),he⟩
#print axioms stationary_witness

end
end MAIS.O4.Select
