import FamilyBoundImage

/-! Bound (B1) of Section 10.5.2. The family may have positive dimension.
Only its incidence on the given parameter set is required to be
semialgebraic. No assumptions of compactness or regularity are used. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {h n d s r f : ℕ} {A : Set E} {V : E → Reg}

/-- All exact-degree outputs, allowing both the old space and every new
gate and readout to depend on the target. -/
def outputs (A : Set E) (V : E → Reg) (r : ℕ) : Set (VectorAt r) :=
  {v | ∃ x ∈ A, ∃ Y : ℝ[X], Y.natDegree=r ∧ Y≠0 ∧
    (∃ S, Program (V x) 2 S ∧ Y∈S) ∧ vector r Y=v}

def Old (A : Set E) (V : E → Reg) (h n : ℕ) :=
  ∀ x ∈ A, bounded (V x) h ∧ (1 : ℝ[X]) ∈ V x ∧ Module.finrank ℝ (V x) ≤ n

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem high_member (ho : Old A V h n) (hr : 3*h<r) {v : VectorAt r}
    (hv : v ∈ outputs A V r) :
    0<n ∧ r=2*(r/2) ∧ v ∈ envelope A V h (n-1) (r/2) r := by
  obtain ⟨x,hx,Y,hy,_,prog,rfl⟩ := hv
  obtain ⟨hd,one,hn⟩ := ho x hx
  obtain ⟨l,M,N,K,hm,deg,_,hN,h0,hK,eq⟩ :=
    line.completed hd one (show line (V x) 2 Y from prog) (by omega)
  obtain ⟨pos,a,hs⟩ := reserve hd one hn
  obtain ⟨z,hz,ez,ek⟩ := chart_cover hx hd hs hN h0 hK
  refine ⟨pos,by omega,Set.mem_iUnion.mpr ⟨a,?_⟩⟩
  let m : Model (r/2) := fun i => M.coeff i.val
  have hM : mean m=M := mean_eq hm (by omega)
  refine ⟨((z,m),l),⟨⟨hz,Set.mem_univ _⟩,Set.mem_univ _⟩,?_⟩
  change vector r (C l * ((mean m)^2 - (polynomial z.2.1)^2) + polynomial z.2.2) = vector r Y
  rw [hM,ez,ek,eq]

theorem closure_bound (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (hf : dimension A ≤ f) (ho : Old A V h n) (hr : 3*h<r) :
    dimension (closure (outputs A V r)) ≤ f + r/2 + 2*n := by
  rcases (outputs A V r).eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,closure_empty,dimension_empty]
    exact Nat.zero_le _
  have sub : outputs A V r ⊆ envelope A V h (n-1) (r/2) r :=
    fun _ hv' => (high_member ho hr hv').2.2
  have pos := (high_member ho hr hv).1
  apply (dimension_subset_le (closure_mono sub)).trans
  apply (envelope_dimension ha hi (n-1) (r/2) r).trans
  omega

/-- This also covers families whose *closure* has interior. -/
theorem bound_of_closure (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (hf : dimension A ≤ f) (ho : Old A V h n) (hr : 3*h<r)
    (hit : (interior (closure (outputs A V r))).Nonempty) :
    ∃ s : ℕ, r=2*s ∧ s ≤ 2*n-1+f := by
  obtain ⟨v,hv⟩ := closure_nonempty_iff.mp (hit.mono interior_subset)
  obtain ⟨pos,deg,_⟩ := high_member ho hr hv
  have full : ShowsDim (closure (outputs A V r)) (r+1) := by
    refine ⟨LinearMap.id,?_⟩
    simpa using hit
  have b := full.le.trans (closure_bound ha hi hf ho hr)
  exact ⟨r/2,deg,by omega⟩

/-- B1 for the unrestricted union over a real semialgebraic parameter
family. Density and nonempty interior are tested at the exact degree. -/
theorem two_product_B1 (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (hf : dimension A ≤ f) (ho : Old A V h n) (hr : 3*h<r)
    (hit : (interior (outputs A V r)).Nonempty ∨ domain r ⊆ closure (outputs A V r)) :
    ∃ s : ℕ, r=2*s ∧ s ≤ 2*n-1+f := by
  apply bound_of_closure ha hi hf ho hr
  rcases hit with op|dense
  · exact op.mono (interior_mono subset_closure)
  exact (domain_nonempty r).mono (interior_maximal dense (domain_open r))

#print axioms high_member
#print axioms closure_bound
#print axioms bound_of_closure
#print axioms two_product_B1
end
end MF25.FullOrbit.FamilyBound
