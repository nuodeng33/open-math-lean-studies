import MirrorCompare

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]


abbrev Word := Table (Fin 21) ℚ
abbrev Sym := Signed (Fin 21)
abbrev detVector : Word := vol (Fin 21) ℚ

section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
theorem solveOneCoordinate (A : Submodule ℚ (Table ι ℚ)) (stable : ∀ v ∈ A, ∀ s,
      tableAct ℚ ι s v ∈ A) :
    (vol ι ℚ) ∈ A ↔ ∃ v ∈ A, projector ι ℚ v id ≠ 0 := by
  apply spanFromProjection
  intro v hv
  simp only [projector,avg,LinearMap.smul_apply,LinearMap.sum_apply]
  exact A.smul_mem _ (A.sum_mem fun i _ => A.smul_mem _ (stable v hv i))

def ProjectionStatement (a : Signed ι →* M) : Prop :=
    IsIdempotentElem (algebraElement (signedChar ℚ ι) a) ∧
    (∀ L : MonoidAlgebra ℚ M →ₗ[ℚ] Module.End ℚ (Table ι ℚ),
      (∀ s, L (MonoidAlgebra.of ℚ M (a s)) = tableAct ℚ ι s) →
      L (algebraElement (signedChar ℚ ι) a) = projector ι ℚ) ∧
    (∀ v : (Table ι ℚ), v ∈ LinearMap.range (projector ι ℚ) ↔ ∃ c : ℚ, v = c • (vol ι ℚ)) ∧
    (vol ι ℚ) ≠ 0 ∧ projector ι ℚ (vol ι ℚ) = (vol ι ℚ) ∧
    (∃ A : Submodule ℚ (Table ι ℚ), (∀ v ∈ A, ∀ s, tableAct ℚ ι s v ∈ A) ∧
      (∀ v ∈ A, projector ι ℚ v = 0) ∧ (vol ι ℚ) ∉ A)

theorem eachSize (j : ι) (a : Signed ι →* M) : ProjectionStatement a :=
  ⟨input signedSquare a,fun L h => (groupProjection a L h).2.1,projectsToLine,
    volumeNotZero,fixesVolume,⟨unchanged ℚ j,invariantSubspace j,projectsToZero j,misses j⟩⟩


end

theorem twentyOne (a : Sym →* M) : ProjectionStatement a :=
  eachSize 0 a

theorem split (j : Fin 21) :
    (∀ s : Sym, ∀ v, reflect ℚ j (tableAct ℚ (Fin 21) s v) =
      tableAct ℚ (Fin 21) s (reflect ℚ j v)) ∧
    (∀ v, reflect ℚ j (reflect ℚ j v) = v) ∧
    reflect ℚ j detVector = -detVector ∧
    (∀ v ∈ unchanged ℚ j, projector (Fin 21) ℚ v = 0) ∧
    detVector ∉ unchanged ℚ j :=
  ⟨commutes j,involution j,signOnVolume j,projectsToZero j,misses j⟩


end ProjectSign
