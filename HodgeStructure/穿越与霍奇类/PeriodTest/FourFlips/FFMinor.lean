import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! An exchange bound for a rank-one matrix perturbed at indexed positions. -/
namespace FourFlips

variable {K X Y : Type} [Field K]

def line (u v : X → K) : Prop := ∀ i j, u i * v j = u j * v i

def flat (u q : X → K) (v p : Y → K) : Prop :=
  ∀ i j a b,
    (u i * v a + q i * p a) * (u j * v b + q j * p b) =
    (u j * v a + q j * p a) * (u i * v b + q i * p b)

theorem perturb {u q : X → K} {v p : Y → K} (h : flat u q v p) :
    line u q ∨ line v p := by
  by_cases hx : line u q
  · exact Or.inl hx
  unfold line at hx
  rw [not_forall] at hx
  obtain ⟨i,hi⟩ := hx
  rw [not_forall] at hi
  obtain ⟨j,hj⟩ := hi
  right
  intro a b
  have hh : (u i*q j-u j*q i) * (v a*p b-v b*p a) = 0 := by
    calc
      _ = (u i * v a + q i * p a) * (u j * v b + q j * p b)
          - (u j * v a + q j * p a) * (u i * v b + q i * p b) := by ring
      _ = 0 := sub_eq_zero.mpr (h i j a b)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hj))

theorem common {v p q : Y → K} {a : Y} (h : v a ≠ 0)
    (hp : line v p) (hq : line v q) : line p q := by
  intro i j
  apply mul_left_cancel₀ (mul_ne_zero h h)
  calc
    _ = (v a*p i)*(v a*q j) := by ring
    _ = (v a*p j)*(v a*q i) := by
      rw [hp a i,hq a j,hp a j,hq a i]
      ring
    _ = _ := by ring

variable {ι : Type} [DecidableEq ι]

theorem exchange {A : Finset ι} (hA : 7 ≤ A.card)
    {u : X → K} {v : Y → K} {p : ι → Y → K} {q : ι → X → K}
    (hv : ∃ a, v a ≠ 0)
    (hp : ∀ i ∈ A, ∀ j ∈ A, line (p i) (p j) → i = j)
    (hq : ∀ S : Finset ι, S ⊆ A → 6 ≤ S.card → ∃ i ∈ S, ¬line u (q i)) :
    ∃ i ∈ A, ¬ flat u (q i) v (p i) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨i,hi,h₁⟩ := hq A (Finset.Subset.refl _) (by omega)
  have hj' : 6 ≤ (A.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,h₂⟩ := hq (A.erase i) (Finset.erase_subset i A) hj'
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  by_cases h : flat u (q i) v (p i)
  · refine ⟨j,hj,fun g ↦ hne (hp j hj i hi ?_)⟩
    exact common ha ((perturb g).resolve_left h₂) ((perturb h).resolve_left h₁)
  exact ⟨i,hi,h⟩

end FourFlips