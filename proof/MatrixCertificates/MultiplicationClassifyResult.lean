module

public import MatrixCertificates.MultiplicationOcticComplete
public import MatrixCertificates.MultiplicationClassifyStart
public import MatrixCertificates.MultiplicationDichotomy

@[expose] public section

/-! Classify which real degree-32 coefficient charts must be tested for
Euclidean density. No density assertion for their union is assumed. -/
namespace MultiplicationBudget.Classify32
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section

/-- All 35 factor/output weights are variable here. Fixed-coordinate slices
used to certify local ranks are not imposed by this definition. -/
def dominantOutputs : Set (Fin 33 → ℝ) :=
  {v | v (Fin.last 32)≠0 ∧ ∃ s : Rank32.Shape, ∃ t : Fin 35→ℝ, ∀ i : Fin 33,
    v i = (Rank32.wire s (fun j=>C (t j)) X).coeff i}

theorem dominant_subset : dominantOutputs ⊆ Upper.coefficientOutputs 32 := by
  rintro v ⟨lead,s,t,eq⟩
  let p := Rank32.wire s (fun j=>C (t j)) X
  have size : p.natDegree=32 := by
    apply Nat.le_antisymm (wire_degree s t)
    apply le_natDegree_of_ne_zero
    change p.coeff (Fin.last 32).val ≠ 0
    rw [← eq]
    exact lead
  exact ⟨p,6,le_rfl,wire_computes s t,size,eq⟩

private theorem pad {K : Type*} [Field K] {V : Space K} {p : K[X]} {m n : ℕ}
    (prog : Computes V m p) (h : m≤n) : Computes V n p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using prog
  | succ d ih =>
    exact .gate (f:=(0:K[X])) (g:=0) (Submodule.zero_mem _) (Submodule.zero_mem _) (by simpa using ih)

/-- Every omitted circuit family lies in one fixed proper polynomial zero
set (including degenerate charts, pivot cancellations and redundant gates). -/
theorem cover_with_hypersurface :
    ∃ q : Relation, q ≠ 0 ∧ Upper.coefficientOutputs 32 ⊆
      dominantOutputs ∪ {v | MvPolynomial.eval v q=0} := by
  obtain ⟨q,hq,ok⟩ := of_octic octic_complete
  refine ⟨q,hq,?_⟩
  rintro v ⟨p,n,hn,hp,degree,entries⟩
  let u : Empty→ℝ := fun _=>0
  have initial : spec u ([Polynomial.X] : Symbolic.Basis Empty) = [Polynomial.X] := by simp [spec]
  have result := ok u (inputs ℝ) p (by rw [initial]; exact compatible_start)
    (by rw [initial];exact inputs_le) (pad hp hn) degree
  rcases result with ⟨s,t,model⟩|excluded
  · left
    have nz : p ≠ 0 := by intro z; rw [z,natDegree_zero] at degree; omega
    refine ⟨?_,s,t,fun i=>model ▸ entries i⟩
    rw [entries]
    change p.coeff 32 ≠ 0
    rw [←degree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  · right
    have ev : v=fun i : Fin 33=>p.coeff i := funext entries
    rw [ev]
    exact excluded

theorem six_dense_iff_three_charts :
    SixDenseAt 32 ↔ ∀ v : Fin 33→ℝ, v (Fin.last 32)≠0 → v∈closure dominantOutputs := by
  obtain ⟨P,hn,cover⟩ := cover_with_hypersurface
  let U : Set (Fin 33→ℝ) := {v | v (Fin.last 32)≠0}
  have opn : IsOpen U := isOpen_ne_fun (continuous_apply (Fin.last 32)) continuous_const
  constructor
  · intro h
    have sub : U ⊆ closure (dominantOutputs ∪ {v | MvPolynomial.eval v P=0}) :=
      fun x hx=>(closure_mono cover) (h x hx)
    exact fun x hx=> (Dimension.discard_algebraic_pieces P hn _ _ _ opn (fun _ e=>e)).mp sub hx
  · intro h v lead
    exact closure_mono dominant_subset (h v lead)

theorem dSix_eq_32_iff_three_charts :
    dSix = 32 ↔ ∀ v : Fin 33→ℝ, v (Fin.last 32)≠0 → v∈closure dominantOutputs :=
  dSix_eq_thirty_two_iff.trans six_dense_iff_three_charts

end
end MultiplicationBudget.Classify32

#print axioms MultiplicationBudget.Classify32.six_dense_iff_three_charts
