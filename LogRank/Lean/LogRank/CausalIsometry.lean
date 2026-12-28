module

public import LogRank.IsometricProbe

/-! Orthogonal transitions from one word to another. Step i can
use the previously written output and the unread strict suffix.
The alphabet can be any finite set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

abbrev Word (I : Type) (n : ℕ) := Fin n → I

abbrev Stages (I : Type) (n : ℕ) :=
  Fin n → Word I n → Word I n → I → I → ℝ

variable {A : Stages I n}

def Context (i : Fin n) (x y x' y' : Word I n) :=
  (∀ j, j < i → x j = x' j) ∧ (∀ j, i < j → y j = y' j)

def Causal (A : Stages I n) :=
  ∀ i x y x' y', Context i x y x' y' → A i x y = A i x' y'

def path (A : Stages I n) (x y : Word I n) := ∏ i, A i x y (x i) (y i)

abbrev prepend (u : I) (x : Word I n) : Word I (n+1) := Fin.cons u x

def after (A : Stages I (n+1)) (u : I) : Stages I n :=
  fun i x y => A i.succ (prepend u x) (prepend u y)

theorem Causal.after_step {L : Stages I (n+1)} (h : Causal L) (u : I) :
    Causal (after L u) := by
  intro i x y z w he
  apply h
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => simp [prepend]
    | succ j => simpa [prepend] using he.1 j
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa [prepend] using he.2 j

theorem Causal.start {L : Stages I (n+1)} (h : Causal L)
    (u v : I) (x y : Word I n) :
    L 0 (prepend u x) (prepend v y) = L 0 (prepend v y) (prepend v y) := by
  apply h
  exact ⟨fun _ hj => False.elim ((Fin.not_lt_zero _) hj), fun _ _ => rfl⟩

theorem Causal.first {L : Stages I (n+1)} (h : Causal L)
    (u v : I) (x y : Word I n) :
    path L (prepend u x) (prepend v y) =
    L 0 (prepend v y) (prepend v y) u v * path (after L u) x y := by
  rw [path,Fin.prod_univ_succ,h.start]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [prepend,Fin.cons_succ,after]
  have he : L i.succ (prepend u x) (prepend v y) =
      L i.succ (prepend u x) (prepend u y) := by
    apply h
    refine ⟨fun _ _ => rfl,?_⟩
    intro j
    cases j using Fin.cases <;> simp [prepend]
  rw [show L i.succ (Fin.cons u x) (Fin.cons v y) = _ from he]

theorem words_sum [Fintype I] (f : Word I (n+1) → ℝ) :
    ∑ x, f x = ∑ (u : I), ∑ x : Word I n, f (prepend u x) := by
  let e : I × Word I n ≃ Word I (n+1) := Fin.consEquiv (fun _ => I)
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

variable [Fintype I]

theorem isometry (h : Causal A) (ha : ∀ i x y, Iso (A i x y)) :
    Iso (path A) := by
  classical
  induction n with
  | zero =>
    intro y z
    rw [Subsingleton.elim y z]
    simp [path]
  | succ n ih =>
    intro y' z'
    obtain ⟨⟨v,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => I)).surjective y'
    obtain ⟨⟨w,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => I)).surjective z'
    change (∑ x, path A x (prepend v y) * path A x (prepend w z)) =
      @ite ℝ (prepend v y = prepend w z) (Classical.propDecidable _) 1 0
    rw [words_sum]
    let K := fun v y => A 0 (prepend v y) (prepend v y)
    have he (u : I) :
        (∑ x, path A (prepend u x) (prepend v y)*path A (prepend u x) (prepend w z)) =
          K v y u v*K w z u w*(if y=z then (1:ℝ) else 0) := by
      have hp := ih (h.after_step u) (fun i x y => ha i.succ _ _)
      have hh : (∑ x, path (after A u) x y * path (after A u) x z) = if y=z then (1:ℝ) else 0 := by
        exact (hp y z).trans (by split_ifs <;> rfl)
      rw [← hh,mul_sum]
      refine sum_congr rfl (fun x _ => ?_)
      rw [h.first,h.first]
      unfold K
      ring
    simp only [he]
    by_cases hy : y=z
    · subst z
      have hw : K w y = K v y := by
        apply h
        refine ⟨fun _ hj => False.elim ((Fin.not_lt_zero _) hj),?_⟩
        intro j;cases j using Fin.cases <;> simp [prepend]
      simp only [hw,↓reduceIte,mul_one]
      rw [show ∑ u, K v y u v * K v y u w = _ from ha 0 _ _ v w]
      simp [prepend]
    simp [hy,prepend]

end LogRank.Paths
