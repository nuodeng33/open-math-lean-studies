module

public import LogRank.SelectorBill

/-! A single test charges at least the number of distinguishable
address words on its data coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}
variable {K : Type} [Fintype K] {H : K → Finset (J ⊕ X)}
    {p q s d m : ℕ}

def signature (H : K → Finset (J ⊕ X)) (g : X → X → Bool) (k : K) (x : X) :=
  fun i : {i // Sum.inr i ∈ H k} => g i.val x

omit [DecidableEq X] [DecidableEq J] [Fintype J] [Nonempty X] [Fintype X] [Fintype K] in
theorem signature_match (H : K → Finset (J ⊕ X)) (g : X → X → Bool) (k : K) (x y : X) :
    matchesAt (addr g) H x (k,y) = true ↔ signature H g k x = signature H g k y := by
  unfold matchesAt
  simp only [decide_eq_true_eq]
  refine ⟨fun h => funext fun i => h _ i.property,fun h i hi => ?_⟩
  cases i with
  | inl j => rfl
  | inr i => exact congrFun h ⟨i,hi⟩

omit [DecidableEq X] [DecidableEq J] [Fintype J] [Nonempty X] in
theorem patterns {Y : Type} [Fintype Y] (k : K) (p : Y → X)
    (hp : Function.Injective (signature H g k ∘ p)) :
    Fintype.card Y ≤ (bitMatrix (matchesAt (addr g) H)).rank := by
  classical
  let M := bitMatrix (matchesAt (addr g) H)
  have he : M.submatrix p (fun i => (k,p i)) = (1 : Matrix Y Y ℝ) := by
    ext i j
    have hh : signature H g k (p i) = signature H g k (p j) ↔ i = j := hp.eq_iff
    simp only [M,Matrix.submatrix_apply,bitMatrix_apply,signature_match,hh,Matrix.one_apply]
  have hr := M.rank_submatrix_le p (fun i => (k,p i))
  rwa [he,Matrix.rank_one] at hr

omit [DecidableEq X] [DecidableEq J] [Fintype J] [Nonempty X] in
theorem encode_test (H : K → Finset (J ⊕ X)) (g : X → X → Bool) (k : K) :
    ∃ p : X → Fin (bitMatrix (matchesAt (addr g) H)).rank,
      ∀ x y, p x = p y → signature H g k x = signature H g k y := by
  classical
  let T := signature H g k
  let _ := Fintype.ofFinite (Set.range T)
  choose u hu using fun i : Set.range T => i.property
  have hi : Function.Injective (T ∘ u) := by
    intro x y he
    exact Subtype.ext ((hu x).symm.trans (he.trans (hu y)))
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (α := Set.range T) (β := Fin (bitMatrix (matchesAt (addr g) H)).rank)
    (by rw [Fintype.card_fin];exact patterns k u hi)
  exact ⟨fun x => l (Set.rangeFactorization T x), fun x y h => congrArg Subtype.val (l.injective h)⟩

end LogRank.Contexts.Selector
