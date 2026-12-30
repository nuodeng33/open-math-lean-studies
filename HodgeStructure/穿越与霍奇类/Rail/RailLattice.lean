import RailBest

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

variable {W : ∀ i, Submodule K (V i)}

theorem follows_bot (A : ∀ i j, E i j → (V i →ₗ[K] V j)) :
    Follows A ⊥ := fun i j a => by simp

theorem follows_join (hu : Follows A U) (hw : Follows A W) :
    Follows A (U ⊔ W) := by
  intro i j a
  rw [Pi.sup_apply,Pi.sup_apply,Submodule.map_sup]
  exact sup_le_sup (hu i j a) (hw i j a)

theorem follows_meet (hu : Follows A U) (hw : Follows A W) :
    Follows A (U ⊓ W) := by
  intro i j a
  rw [Pi.inf_apply,Pi.inf_apply]
  exact le_inf ((Submodule.map_mono inf_le_left).trans (hu i j a))
    ((Submodule.map_mono inf_le_right).trans (hw i j a))


variable [Fintype I] {w : I → ℝ}

variable [∀ i, FiniteDimensional K (V i)]

theorem add_score : score w (U ⊔ W) + score w (U ⊓ W) = score w U + score w W := by
  unfold score
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add,← mul_add,Pi.sup_apply,Pi.inf_apply,← Nat.cast_add,← Nat.cast_add]
  unfold width
  rw [Submodule.finrank_sup_add_finrank_inf_eq]

theorem best_join (hu : Best A w U) (hw : Best A w W) : Best A w (U ⊔ W) := by
  refine ⟨follows_join hu.1 hw.1,fun X hx => ?_⟩
  linarith only [hu.2 X hx,hw.2 _ (follows_meet hu.1 hw.1),add_score (w := w) (U := U) (W := W)]

theorem best_meet (hu : Best A w U) (hw : Best A w W) : Best A w (U ⊓ W) := by
  refine ⟨follows_meet hu.1 hw.1,fun X hx => ?_⟩
  linarith only [hu.2 X hx,hw.2 _ (follows_join hu.1 hw.1),add_score (w := w) (U := U) (W := W)]

theorem strict_score (h : U ≤ W)
    (hv : score (fun _ => (1 : ℝ)) W ≤ score (fun _ => (1 : ℝ)) U) : U = W := by
  have ht (i : I) (_ : i ∈ (univ : Finset I)) : width (U i) ≤ width (W i) :=
    Submodule.finrank_mono (h i)
  simp only [score,one_mul,← Nat.cast_sum,Nat.cast_le] at hv
  have he := (sum_eq_sum_iff_of_le ht).mp (le_antisymm (sum_le_sum ht) hv)
  exact funext fun i => strict_width (h i) (he i (mem_univ i))

end
end QuiverTransport
