import RailTransfer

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

def score (w : I → ℝ) (U : ∀ i, Submodule K (V i)) : ℝ :=
  ∑ i, w i * width (U i)

def Best (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ)
    (U : ∀ i, Submodule K (V i)) : Prop :=
  Follows A U ∧ ∀ W, Follows A W → score w W ≤ score w U


variable [Fintype J] [∀ i, FiniteDimensional K (V i)] {n : ℕ}

theorem expand_score (J : Type*) [Fintype J] :
    score w (expand J U) = (Fintype.card J : ℝ) * score w U := by
  unfold score expand
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [width_copies,Nat.cast_mul]
  ring

theorem recover_score (hd : ∀ i, finrank K (V i) ≤ n) :
    ∑ k ∈ range (Fintype.card J * n.factorial), score w (sectionAt n S k) =
       (n.factorial : ℝ) * score w S := by
  unfold score
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Nat.cast_sum,recover hd,Nat.cast_mul]
  ring

theorem bound (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n) (hs : Follows B S)
    {a : ℝ} (hu : ∀ U, Follows A U → score w U ≤ a) :
    score w S ≤ (Fintype.card J : ℝ) * a := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n.factorial by positivity)
  rw [← recover_score hd]
  refine (sum_le_sum (fun k _ => hu _ (downward h hd hs k))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem best_up (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n) (hu : Best A w U) :
    Best B w (expand J U) := by
  refine ⟨upward h hu.1, fun S hs => ?_⟩
  rw [expand_score]
  exact bound h hd hs hu.2

theorem best_down (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hu : Best A w U) (hs : Best B w S) {k : ℕ}
    (hk : k < Fintype.card J * n.factorial) : Best A w (sectionAt n S k) := by
  have hsum : ∑ j ∈ range (Fintype.card J * n.factorial), score w (sectionAt n S j) =
      ∑ _j ∈ range (Fintype.card J * n.factorial), score w U := by
    rw [recover_score hd,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    have he : score w S = score w (expand J U) :=
      le_antisymm ((best_up h hd hu).2 _ hs.1) (hs.2 _ (upward h hu.1))
    rw [he, expand_score]
    ring
  have he := (sum_eq_sum_iff_of_le (fun j _ => hu.2 _ (downward h hd hs.1 j))).mp
    hsum k (mem_range.mpr hk)
  exact ⟨downward h hd hs.1 k,fun W hw => (hu.2 W hw).trans_eq he.symm⟩

end
end QuiverTransport
