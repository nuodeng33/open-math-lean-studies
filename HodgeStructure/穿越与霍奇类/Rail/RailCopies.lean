import RailRank

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {J : Type*}

def copies (J : Type*) (U : Submodule K V) : Submodule K (J → V) :=
  Submodule.pi Set.univ (fun _ => U)

theorem mem_copies (U : Submodule K V) {x : J → V} :
    x ∈ copies J U ↔ ∀ i, x i ∈ U := by
  simp [copies, Submodule.mem_pi]

def copiesEquiv (J : Type*) (U : Submodule K V) : (J → U) ≃ₗ[K] copies J U where
  toFun x := ⟨fun i => x i, (mem_copies U).mpr fun i => (x i).property⟩
  invFun y := fun i => ⟨y.1 i, (mem_copies U).mp y.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copies_mono {U Z : Submodule K V} (h : U ≤ Z) : copies J U ≤ copies J Z := by
  intro x hx
  exact (mem_copies Z).mpr fun i => h ((mem_copies U).mp hx i)

theorem copies_inf (U Z : Submodule K V) :
    copies J (U ⊓ Z) = copies J U ⊓ copies J Z := by
  apply le_antisymm (le_inf (copies_mono inf_le_left) (copies_mono inf_le_right))
  intro x hx
  exact (mem_copies _).mpr fun i =>
    ⟨(mem_copies U).mp hx.1 i, (mem_copies Z).mp hx.2 i⟩

variable [FiniteDimensional K V] [Fintype J]

theorem width_copies (U : Submodule K V) :
    width (copies J U) = Fintype.card J * width U := by
  unfold width
  rw [← (copiesEquiv J U).finrank_eq, Module.finrank_pi_fintype]
  simp

def countAt (S : Submodule K (J → V)) (U : Submodule K V) :=
  width (S ⊓ copies J U)

omit [Fintype J] [FiniteDimensional K V] in
theorem countAt_top (S : Submodule K (J → V)) :
    countAt S ⊤ = width S := by
  have hp : S ≤ copies J ⊤ := by
    intro x _
    exact (mem_copies ⊤).mpr fun _ => Submodule.mem_top
  unfold countAt
  rw [inf_eq_left.mpr hp]

theorem countAt_bound (S : Submodule K (J → V)) (U : Submodule K V) :
    countAt S U ≤ Fintype.card J * width U := by
  rw [← width_copies (J := J)]
  exact Submodule.finrank_mono inf_le_right

theorem countAt_bot (S : Submodule K (J → V)) : countAt S ⊥ = 0 := by
  exact Nat.eq_zero_of_le_zero (by simpa [width] using countAt_bound S ⊥)

end
end QuiverTransport
