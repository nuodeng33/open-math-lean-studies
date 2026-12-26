module
public import MatrixCertificates.RationalHighObstruction
import all MatrixCertificates.RationalHighObstruction
@[expose] public section
namespace MultiplicationBudget.RationalChart
open Set MvPolynomial
noncomputable section

/-- Exact finite-family rational elimination stated in published Lemma 1.15.
All charts retain arbitrary real parameter values and the union is closed only
AFTER taking all images. The nonzero polynomial is over ℚ. -/
theorem finite_rational_cover_eliminates {κ:Type*} [Fintype κ] {r:ℕ}
    (counts:κ→ℕ) (small:∀ k,counts k<r+1)
    (charts:(k:κ)→Fin (r+1)→Coeff (Fin (counts k)))
    (S:Set (Fin (r+1)→ℝ))
    (covers:∀ v∈S,∃ k,∃ u:Fin (counts k)→ℝ,∀ i,v i=evaluate u (charts k i)) :
    ∃ P:Coeff (Fin (r+1)),P≠0 ∧ ∀ v∈closure S,evaluate v P=0 := by
  classical
  have hrel : ∀ k:κ,∃ q:Coeff (Fin (r+1)),q≠0 ∧ ∀ u:Fin (counts k)→ℝ,
      evaluate (fun i=>evaluate u (charts k i)) q=0 := by
    intro k
    exact rational_relation (by simpa using small k) (charts k)
  choose q hq hzero using hrel
  let P := ∏ k,q k
  have hP:P≠0 := Finset.prod_ne_zero_iff.mpr (fun k _=>hq k)
  have hvan:∀ v∈S,evaluate v P=0 := by
    intro v hv
    obtain ⟨k,u,he⟩:=covers v hv
    have e : v=fun i=>evaluate u (charts k i) := funext he
    have hz:evaluate v (q k)=0 := e ▸ hzero k u
    dsimp [P]
    rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ k) hz]
  have hc : Continuous (fun v:Fin (r+1)→ℝ=>evaluate v P) := by
    have he : (fun v:Fin (r+1)→ℝ=>evaluate v P)=(fun v=>MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) P)) := by
      funext v
      simp [evaluate,MvPolynomial.eval_map,MvPolynomial.aeval_def]
    rw [he]
    exact MvPolynomial.continuous_eval _
  have hs : S⊆{v | evaluate v P=0} := fun v hv=>hvan v hv
  have hz : closure S⊆{v | evaluate v P=0} := closure_minimal hs (isClosed_eq hc continuous_const)
  exact ⟨P,hP,fun v hv=>hz hv⟩

#print axioms finite_rational_cover_eliminates
end
end MultiplicationBudget.RationalChart
