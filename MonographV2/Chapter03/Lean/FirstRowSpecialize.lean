import FirstSpecialize
import BRowNaturalFull

/-! Apply the guarded specialization theorem to the actual eleven
coefficients at X^32. Both low independent displacement coordinates
are retained. Zero and nonzero slots are prescribed separately. -/
namespace MultiplicationBudget.BReflection.FreeRows
open Polynomial BRowBridge OrderedB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

def input {A : Type} (x : Fin 11 → A) : RowInput A :=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10⟩

def vec {A : Type} (w : RowInput A) : Fin 11 → A :=
  ![w.a,w.b,w.d,w.f,w.g,w.x,w.t,w.u,w.c,w.s,w.r]

theorem input_vec {A : Type} (w : RowInput A) : input (vec w)=w := rfl

def universal : Fin 11 → MvPolynomial (Fin 11) ℚ :=
  rows (X^32) (input MvPolynomial.X)

theorem universal_eval {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
    (x : Fin 11 → E) (i : Fin 11) :
    MvPolynomial.aeval x (universal i) = rows (X^32) (input x) i := by
  let A := MvPolynomial (Fin 11) ℚ
  let φ := MvPolynomial.aeval x (R:=ℚ)
  have hh : Centered (X^32 : A[X]) 32 := by
    have h := NormalB.target_top (fun _ : Fin 31 => (0:A))
    simpa [NormalB.target,NormalB.series] using h
  have hm : mapInput φ (input MvPolynomial.X)=input x := by
    simp only [mapInput,input,φ,MvPolynomial.aeval_X]
  have h := congrFun (rows_map φ hh (input MvPolynomial.X)) i
  rw [Polynomial.map_pow,Polynomial.map_X,hm] at h
  exact h

theorem specialize {σ ι γ : Type} [Finite ι] [Finite γ]
    {E : Type} [Field E] [CharZero E] (y : σ → E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
    (zero : ι → Fin 11) (guard : γ → Fin 11) (w : RowInput E)
    (hr : ∀ i, rows (X^32) w i=0)
    (hz : ∀ i, vec w (zero i)=0) (hg : ∀ j, vec w (guard j)≠0) :
    ∃ q : ℚ[X], Irreducible q ∧ Odd (Module.finrank ℚ (AdjoinRoot q)) ∧
      ∃ x : Fin 11 → AdjoinRoot q, (∀ i, rows (X^32) (input x) i=0) ∧
        (∀ i, x (zero i)=0) ∧ (∀ j, x (guard j)≠0) := by
  let sys : Fin 11 ⊕ ι → MvPolynomial (Fin 11) ℚ :=
    Sum.elim universal (fun i => MvPolynomial.X (zero i))
  let nonzero : γ → MvPolynomial (Fin 11) ℚ := fun j => MvPolynomial.X (guard j)
  have hsys (i) : MvPolynomial.aeval (vec w) (sys i)=0 := by
    rcases i with i|i
    · change MvPolynomial.aeval (vec w) (universal i)=0
      rw [universal_eval,input_vec,hr]
    · change MvPolynomial.aeval (vec w) (MvPolynomial.X (zero i) : MvPolynomial _ ℚ)=0
      rw [MvPolynomial.aeval_X,hz]
  have hguard (j) : MvPolynomial.aeval (vec w) (nonzero j)≠0 := by
    simpa only [nonzero,MvPolynomial.aeval_X] using hg j
  obtain ⟨q,hq,hd,z,h0,h1⟩ :=
    specialize_independent_labels y hy ho sys nonzero (vec w) hsys hguard
  let : Fact (Irreducible q) := ⟨hq⟩
  refine ⟨q,hq,hd,z,?_,?_,?_⟩
  · intro i
    rw [←universal_eval]
    exact h0 (Sum.inl i)
  · intro i
    simpa only [sys,Sum.elim_inr,MvPolynomial.aeval_X] using h0 (Sum.inr i)
  · intro j
    simpa only [nonzero,MvPolynomial.aeval_X] using h1 j

#print axioms input_vec
#print axioms universal_eval
#print axioms specialize
end
end MultiplicationBudget.BReflection.FreeRows
