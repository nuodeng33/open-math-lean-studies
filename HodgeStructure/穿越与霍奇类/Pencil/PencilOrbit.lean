import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Static row closure for differential operators in any number of directions.
Coefficients may vary. No commutation between different directions is assumed. -/
noncomputable section
open Module Submodule
namespace PencilRows

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

structure Rule (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (I : Type*) where
  act : I → V →+ V
  d : I → K → K
  Leibniz : ∀ i a v, act i (a • v) = d i a • v + a • act i v

variable (D : Rule K V I) (S : Set V)

def step : ℕ → Set V
  | 0 => S
  | n+1 => step n ∪ {x | ∃ i v, v ∈ step n ∧ D.act i v = x}

def rows (n : ℕ) : Submodule K V := span K (step D S n)

theorem mono : Monotone (rows D S) :=
  monotone_nat_of_le_succ (fun n => span_mono (by
    rw [step]
    exact Set.subset_union_left))

theorem base (n : ℕ) : span K S ≤ rows D S n :=
  mono D S (Nat.zero_le n)

theorem next (i : I) (n : ℕ) {v : V} (h : v ∈ rows D S n) :
    D.act i v ∈ rows D S (n+1) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    exact subset_span (s := step D S (n+1)) (by
      rw [step]
      exact Or.inr ⟨i,x,hx,rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [D.Leibniz]
    exact add_mem (Submodule.smul_mem _ _ (mono D S (Nat.le_succ n) hx))
      (Submodule.smul_mem _ _ ih)

theorem stable {n : ℕ} (h : rows D S n = rows D S (n+1)) (m : ℕ) :
    rows D S m ≤ rows D S n := by
  apply span_le.mpr
  induction m with
  | zero => exact (subset_span.trans (base D S n))
  | succ m ih =>
    rw [step]
    rintro x (hx | ⟨i,v,hv,rfl⟩)
    · exact ih hx
    · exact h.symm ▸ next D S i n (ih hv)

variable [FiniteDimensional K V]

theorem bounded (U : ℕ → Submodule K V) (hm : Monotone U) :
    ∃ i ≤ finrank K V - finrank K (U 0), U i = U (i+1) := by
  let b := finrank K V - finrank K (U 0)
  by_contra! h
  have grow : ∀ n ≤ b+1, finrank K (U 0) + n ≤ finrank K (U n) := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ b := by omega
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hm (Nat.le_succ j)) (h j hj'))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
  have := grow (b+1) le_rfl
  have := (U (b+1)).finrank_le
  unfold b at *
  omega

def budget : ℕ := finrank K V - finrank K (span K S)

theorem saturation (m : ℕ) : rows D S m ≤ rows D S (budget (K := K) S) := by
  obtain ⟨i,hi,he⟩ := bounded (rows D S) (mono D S)
  exact (stable D S he m).trans (mono D S hi)

end PencilRows
end