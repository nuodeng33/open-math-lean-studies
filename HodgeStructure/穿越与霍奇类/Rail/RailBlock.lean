import RailExist

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K I J : Type*} [Field K] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {E : I → I → Type*}
  {A : ∀ i j, E i j → (V i →ₗ[K] V j)}
  {B : ∀ i j, E i j → ((J → V i) →ₗ[K] (J → V j))}
  {S : ∀ i, Submodule K (J → V i)}
  {U : ∀ i, Submodule K (V i)}

variable {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  {D : ∀ i j, E i j → (W i →ₗ[K] W j)}
  {T : ∀ i, V i →ₗ[K] W i} {Z : ∀ i, Submodule K (W i)}

/-- Only the projected defect of the square is prescribed. -/
def Square (A : ∀ i j, E i j → (V i →ₗ[K] V j))
    (D : ∀ i j, E i j → (W i →ₗ[K] W j))
    (T : ∀ i, V i →ₗ[K] W i)
    (U : ∀ i, Submodule K (V i)) (Z : ∀ i, Submodule K (W i)) :=
  ∀ i j a, ∀ x ∈ U i, T j (A i j a x) - D i j a (T i x) ∈ Z j

def innerPart (T : ∀ i, V i →ₗ[K] W i)
    (U : ∀ i, Submodule K (V i)) (Z : ∀ i, Submodule K (W i)) :=
  fun i => U i ⊓ (Z i).comap (T i)

def outerPart (T : ∀ i, V i →ₗ[K] W i)
    (U : ∀ i, Submodule K (V i)) (Z : ∀ i, Submodule K (W i)) :=
  fun i => Z i ⊔ (U i).map (T i)

theorem inner_closed (hu : Follows A U) (hz : Follows D Z) (h : Square A D T U Z) :
    Follows A (innerPart T U Z) := by
  intro i j a
  apply Submodule.map_le_iff_le_comap.mpr
  intro x hx
  have h₁ := Submodule.map_le_iff_le_comap.mp (hu i j a) hx.1
  have h₂ := hz i j a (Submodule.mem_map.mpr ⟨T i x,hx.2,rfl⟩)
  refine ⟨h₁, ?_⟩
  change T j (A i j a x) ∈ Z j
  simpa using (Z j).add_mem (h i j a x hx.1) h₂

theorem outer_closed (hu : Follows A U) (hz : Follows D Z) (h : Square A D T U Z) :
    Follows D (outerPart T U Z) := by
  intro i j a
  unfold outerPart
  rw [Submodule.map_sup]
  apply sup_le ((hz i j a).trans le_sup_left)
  apply Submodule.map_le_iff_le_comap.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  have h₁ : T j (A i j a x) ∈ (U j).map (T j) :=
    Submodule.mem_map.mpr ⟨_,hu i j a (Submodule.mem_map.mpr ⟨x,hx,rfl⟩),rfl⟩
  rw [Submodule.mem_comap,Submodule.mem_sup]
  exact ⟨_,(Z j).neg_mem (h i j a x hx),_,h₁,by abel⟩

end
end QuiverTransport
