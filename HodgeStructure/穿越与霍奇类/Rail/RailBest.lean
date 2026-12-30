import RailValue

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

def Largest (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ)
    (U : ∀ i, Submodule K (V i)) : Prop :=
  Best A w U ∧ ∀ W, Best A w W → W ≤ U

def Smallest (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (w : I → ℝ)
    (U : ∀ i, Submodule K (V i)) : Prop :=
  Best A w U ∧ ∀ W, Best A w W → U ≤ W


variable [Fintype J] [∀ i, FiniteDimensional K (V i)] {n : ℕ}

theorem first_bound [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hs : Best B w S) (hu : Largest A w U) : S ≤ expand J U := by
  have hpos : 0 < Fintype.card J * n.factorial := by positivity
  have hx := best_down h hd hu.1 hs hpos
  exact (sandwich (S := S) hd (Nat.sub_add_cancel hpos)).2.trans (expand_mono (hu.2 _ hx))

theorem last_bound [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hs : Best B w S) (hu : Smallest A w U) : expand J U ≤ S := by
  have hpos : 0 < Fintype.card J * n.factorial := by positivity
  have hx := best_down h hd hu.1 hs (Nat.sub_lt hpos Nat.one_pos)
  exact (expand_mono (hu.2 _ hx)).trans (sandwich (S := S) hd (Nat.sub_add_cancel hpos)).1

theorem retain_max [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hu : Largest A w U) : Largest B w (expand J U) :=
  ⟨best_up h hd hu.1, fun _ hs => first_bound h hd hs hu⟩

theorem retain_min [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hu : Smallest A w U) : Smallest B w (expand J U) :=
  ⟨best_up h hd hu.1, fun _ hs => last_bound h hd hs hu⟩

theorem unique [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n)
    (hu : Best A w U) (huniq : ∀ W, Best A w W → W = U) :
    Best B w S ↔ S = expand J U := by
  constructor
  · intro hs
    exact le_antisymm (first_bound h hd hs ⟨hu,fun X hx => (huniq X hx).le⟩)
      (last_bound h hd hs ⟨hu,fun X hx => (huniq X hx).ge⟩)
  · rintro rfl
    exact best_up h hd hu

end
end QuiverTransport
