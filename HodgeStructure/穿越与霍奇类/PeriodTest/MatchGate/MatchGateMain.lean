import MatchGateExtract
import MatchGateBatch

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] [Fintype ι]

/-- The cut is evaluated on the transformed coordinates. -/
def cut (U : Submodule K (ι → K)) (X : ι → R) : Ideal R :=
  Ideal.span {x | ∃ l ∈ U,line l X = x}

def cuts : List (Submodule K (ι → K)) → (ι → R) → Ideal R
  | [],_ => 1
  | U::T,X => cut U X * cuts T X

theorem one_gate {m : ℕ} (hc : Fintype.card ι = 2*(m+1))
    {U : Submodule K (ι → K)} (hu : m+2 ≤ Module.finrank K U) :
    ∃ l ∈ U, Gate Finset.univ l := by
  classical
  let v : ι → U →ₗ[K] K := fun i => (LinearMap.proj i).comp U.subtype
  have hv : Detects Finset.univ v := by
    intro x h
    exact Subtype.ext (funext fun i => h i (Finset.mem_univ i))
  obtain ⟨x,hx⟩ := extract m Finset.univ v hv hc hu
  exact ⟨x.val,x.property,hx⟩

theorem select_all {m : ℕ} (hc : Fintype.card ι = 2*(m+1))
    {T : List (Submodule K (ι → K))}
    (hu : ∀ U ∈ T,m+2 ≤ Module.finrank K U) :
    ∃ L : List (ι → K), (∀ l ∈ L, Gate Finset.univ l) ∧
      ∀ X : ι → R, principal (batch L X) ≤ cuts T X := by
  induction T with
  | nil =>
    refine ⟨[],by simp,fun X => ?_⟩
    rw [batch,cuts,principal,Ideal.span_singleton_one,Ideal.one_eq_top]
  | cons U T ih =>
    obtain ⟨l,hl,hg⟩ := one_gate hc (hu U (List.mem_cons_self ..))
    obtain ⟨L,hL,hc'⟩ := ih (fun U' h => hu U' (List.mem_cons_of_mem _ h))
    refine ⟨l::L,?_,fun X => ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact hg
      · exact hL _ h
    · rw [cuts,batch,principal,← Ideal.span_singleton_mul_span_singleton]
      have hmem : line l X ∈ cut U X := Ideal.subset_span ⟨l,hl,rfl⟩
      exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) (hc' X)

/-- Any finite prescribed family of cuts of codimension at least half can
be passed simultaneously, to arbitrary prescribed order along the base.
Repeating a cut in T tests its ideal power. -/
theorem half {m : ℕ} (hc : Fintype.card ι = 2*(m+1))
    {T : List (Submodule K (ι → K))}
    (hu : ∀ U ∈ T,m+2 ≤ Module.finrank K U)
    {A : ι → R} {I : Ideal R}
    (hi : I ≤ Ring.jacobson R) (ha : Ideal.span (Set.range A) = I)
    (hz : ∑ i,A i = 0) {φ : R} (hφ : φ-1 ∈ I) (M : ℕ) :
    ∃ r : ι → R, (∀ i,IsUnit (r i) ∧ r i-1 ∈ I^(M+1)) ∧ (∑ i,r i*A i) = 0 ∧
      ∃ s : R, IsUnit s ∧ φ*(∏ i,r i)-s^2 ∈ cuts T (fun i => r i*A i) := by
  obtain ⟨L,hL,hc'⟩ := select_all (R:=R) hc hu
  obtain ⟨r,hr,hz',s,hs,h⟩ := batch_rows hi ha hz hφ M hL
  exact ⟨r,fun i => ⟨unit_cut hi (Ideal.pow_le_self (Nat.succ_ne_zero M) (hr i)),hr i⟩,hz',s,hs,hc' _ h⟩

end MatchGate
