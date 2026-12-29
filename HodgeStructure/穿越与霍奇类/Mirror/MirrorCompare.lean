import MirrorReflection

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def unchanged (K : Type) [Field K] (j : ι) : Submodule K (Table ι K) :=
    LinearMap.ker (reflect K j - LinearMap.id)

omit [CharZero K] in
theorem unchanged_iff (j : ι) (v : Table ι K) :
    v ∈ unchanged K j ↔ reflect K j v = v := by
  simp only [unchanged,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

omit [CharZero K] in
theorem invariantSubspace (j : ι) (v : Table ι K) (hv : v ∈ unchanged K j)
    (s : Signed ι) : tableAct K ι s v ∈ unchanged K j := by
  rw [unchanged_iff,commutes,(unchanged_iff _ _).mp hv]

theorem projectsToZero (j : ι) (v : Table ι K) (hv : v ∈ unchanged K j) :
    projector ι K v = 0 :=
  invisibility j ((unchanged_iff _ _).mp hv)

theorem misses (j : ι) : vol ι K ∉ unchanged K j := by
  intro h
  exact volumeNotZero (fixesVolume.symm.trans (projectsToZero j _ h))

theorem commonOperator (j : ι) :
    IsIdempotentElem (projector ι K) ∧
    (∀ v ∈ unchanged K j, ∀ s, tableAct K ι s v ∈ unchanged K j) ∧
    (∀ v ∈ unchanged K j, projector ι K v = 0) ∧
    (∃ v : Table ι K, v ≠ 0 ∧ projector ι K v = v) ∧
    (∀ v : Table ι K, v ∈ LinearMap.range (projector ι K) ↔ ∃ c : K, v = c • vol ι K) ∧
    vol ι K ∉ unchanged K j :=
  ⟨avg_idempotent signedSquare _,invariantSubspace j,projectsToZero j,
    ⟨_,volumeNotZero,fixesVolume⟩,projectsToLine,misses _⟩

theorem groupProjection (a : Signed ι →* M)
    (L : MonoidAlgebra K M →ₗ[K] Module.End K (Table ι K))
    (h : ∀ s, L (MonoidAlgebra.of K M (a s)) = tableAct K ι s) :
    IsIdempotentElem (algebraElement (signedChar K ι) a) ∧
    L (algebraElement (signedChar K ι) a) = projector ι K ∧
    (∀ v, v ∈ LinearMap.range (L (algebraElement (signedChar K ι) a)) ↔
       ∃ c : K, v = c • vol ι K) ∧
    L (algebraElement (signedChar K ι) a) (vol ι K) = vol ι K := by
  have eq : L (algebraElement (signedChar K ι) a) = projector ι K :=
    apply_algebra (a := a) _ h
  rw [eq]
  exact ⟨input signedSquare a,rfl,projectsToLine,fixesVolume⟩


end ProjectSign
