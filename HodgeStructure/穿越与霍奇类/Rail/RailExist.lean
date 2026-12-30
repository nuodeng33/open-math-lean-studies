import RailLattice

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

variable [Fintype I] {w : I → ℝ}

variable [∀ i, FiniteDimensional K (V i)]

theorem optimize (w : I → ℝ) (D : (∀ i, Submodule K (V i)) → Prop)
    (hd : ∃ U, D U) : ∃ U, D U ∧ ∀ W, D W → score w W ≤ score w U := by
  classical
  let F := fun d : (∀ i, Fin (finrank K (V i) + 1)) => ∑ i, w i * (d i).val
  let L := {x : ℝ | ∃ U, D U ∧ score w U = x}
  have hf : L.Finite := by
    apply (Set.finite_range F).subset
    rintro _ ⟨U,_,rfl⟩
    exact ⟨fun i => ⟨width (U i), Nat.lt_succ_of_le (U i).finrank_le⟩,rfl⟩
  obtain ⟨T,ht⟩ := hd
  have hn : hf.toFinset.Nonempty :=
    ⟨score w T, hf.mem_toFinset.mpr ⟨T,ht,rfl⟩⟩
  obtain ⟨m,hm,hmax⟩ := hf.toFinset.exists_max_image id hn
  obtain ⟨U,hu,rfl⟩ := hf.mem_toFinset.mp hm
  exact ⟨U,hu,fun W hw => hmax _ (hf.mem_toFinset.mpr ⟨W,hw,rfl⟩)⟩

theorem exists_best (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ) :
    ∃ U, Best A w U :=
  optimize w (Follows A) ⟨⊥,follows_bot A⟩

theorem exists_largest (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ) :
    ∃ U, Largest A w U := by
  obtain ⟨U,hu,hm⟩ := optimize (fun _ => 1) (Best A w) (exists_best A w)
  refine ⟨U,hu,fun W hw => ?_⟩
  exact sup_eq_left.mp (strict_score le_sup_left (hm _ (best_join hu hw))).symm

theorem exists_smallest (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ) :
    ∃ U, Smallest A w U := by
  obtain ⟨U,hu,hm⟩ := optimize (fun _ => -1) (Best A w) (exists_best A w)
  refine ⟨U,hu,fun W hw => ?_⟩
  apply inf_eq_left.mp
  apply strict_score inf_le_left
  have h := hm _ (best_meet hu hw)
  simpa [score] using h

end
end QuiverTransport
