module

public import LogRank.EqualBarycenters

/-! A state records a row law and a column law. Matching states
only on their vectors of expected answers will be enough. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {F : Matrix A B ℝ} {w : I → ℝ}

variable {Z J : Type} [Fintype Z] [Fintype J] {c : ℝ}

structure State (A B : Type) [Fintype A] [Fintype B] where
  left : A → ℝ
  right : B → ℝ
  left_ok : Paths.Mass left
  right_ok : Paths.Mass right

structure Move (A B : Type) [Fintype A] [Fintype B] where
  count : ℕ
  weight : Fin count → ℝ
  P : Fin count → A → ℝ
  Q : Fin count → B → ℝ
  mass : Paths.Mass weight
  okP : ∀ i, Paths.Mass (P i)
  okQ : ∀ i, Paths.Mass (Q i)

def Move.start (M : Move A B) (i : Fin M.count) : State A B :=
  ⟨M.P i,mix M.weight M.Q,M.okP i,mass_mix M.mass M.okQ⟩

def Move.stop (M : Move A B) (i : Fin M.count) : State A B :=
  ⟨mix M.weight M.P,M.Q i,mass_mix M.mass M.okP,M.okQ i⟩

def Move.change (M : Move A B) (F : Matrix A B ℝ) := rewardAt F M.weight M.P M.Q

def Same (F : Matrix A B ℝ) (s t : State A B) :=
  (∀ y, avg s.left (fun x => F x y) = avg t.left (fun x => F x y)) ∧
    ∀ x, avg s.right (F x) = avg t.right (F x)

theorem same_self (F : Matrix A B ℝ) (s : State A B) : Same F s s := ⟨fun _ => rfl,fun _ => rfl⟩

def read (T : Potential A B) (s : State A B) := T s.left s.right

variable {T : Potential A B}

theorem Controls.move (ht : Controls F c T) (hi : Invariant F T)
    (M : Move A B) (s t : Fin M.count → State A B)
    (hs : ∀ i, Same F (M.start i) (s i)) (he : ∀ i, Same F (M.stop i) (t i)) :
    M.change F ≤ ∑ i, M.weight i*(read T (s i) - read T (t i)) := by
  have hp := ht.pay M.weight M.P M.Q M.mass M.okP M.okQ
  have hu i : read T (M.start i) = read T (s i) := hi _ _ _ _ (hs i).1 (hs i).2
  have hv i : read T (M.stop i) = read T (t i) := hi _ _ _ _ (he i).1 (he i).2
  simp only [mul_sub,sum_sub_distrib,← hu,← hv]
  exact hp

end LogRank.Saddle
