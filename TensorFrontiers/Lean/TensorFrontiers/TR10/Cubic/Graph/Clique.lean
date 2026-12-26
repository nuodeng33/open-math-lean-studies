module

public import TensorFrontiers.TR10.Cubic.Graph.Adj

/-! The strictly increasing vertex order suffices to visit each clique once. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ} [NeZero n]
  {F : Fin m → Fin 4 → Fin n} {inc : Fin n → List (Fin m)}
  {adj : Fin n → ℕ} {lookup : ℕ → Fin m}
  {p : Fin m → Fin n → ℂ}

/-- Test all four-cliques with least vertex i. The witness index supplied
by lookup is verified by comparing all its bits to the proposed clique.
The final mask rules out extension to a five-clique. -/
def cliqueCheck (F : Fin m → Fin 4 → Fin n) (adj : Fin n → ℕ)
    (lookup : ℕ → Fin m) (i : Fin n) : Bool :=
  let a := higher adj i
  walk (fun j =>
    let b := a &&& higher adj j
    walk (fun k =>
      let c := b &&& higher adj k
      walk (fun l =>
        let u := quad i j k l
        (mask F (lookup u) == u) && ((c &&& higher adj l) == 0)
      ) 2 c
    ) 11 b
  ) 42 a

omit [NeZero n] in
private theorem forward
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true) {J : Finset (Fin n)} (hJ : clique p J)
    {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (hlt : i < j) :
    has (higher adj i) j :=
  has_higher.mpr ⟨hlt, (shares_iff hp hinc ha i j).mp (hJ i hi j hj)⟩

private theorem big_clique
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hc : ∀ i, cliqueCheck F adj lookup i = true)
    {J : Finset (Fin n)} (hJ : clique p J) (hcard : 4 ≤ J.card) :
    J.card = 4 ∧ ∃ t, supp (p t) = J := by
  have h₀ : J.Nonempty := card_pos.mp (by omega)
  let i := J.min' h₀
  have hi : i ∈ J := J.min'_mem h₀
  let A := J.erase i
  have ha' : A.card = J.card - 1 := card_erase_of_mem hi
  have h₁ : A.Nonempty := card_pos.mp (by omega)
  let j := A.min' h₁
  have hj : j ∈ A := A.min'_mem h₁
  let B := A.erase j
  have hb' : B.card = A.card - 1 := card_erase_of_mem hj
  have h₂ : B.Nonempty := card_pos.mp (by omega)
  let k := B.min' h₂
  have hk : k ∈ B := B.min'_mem h₂
  let C := B.erase k
  have hc' : C.card = B.card - 1 := card_erase_of_mem hk
  have h₃ : C.Nonempty := card_pos.mp (by omega)
  let l := C.min' h₃
  have hl : l ∈ C := C.min'_mem h₃
  let D := C.erase l
  have hd' : D.card = C.card - 1 := card_erase_of_mem hl
  have hA : A ⊆ J := erase_subset i _
  have hB : B ⊆ A := erase_subset j _
  have hC : C ⊆ B := erase_subset k _
  have hD : D ⊆ C := erase_subset l _
  have fa {v} (hv : v ∈ A) : has (higher adj i) v :=
    forward hp hinc ha hJ hi (hA hv) (min'_lt_of_mem_erase_min' J h₀ hv)
  have fb {v} (hv : v ∈ B) :
      has (higher adj i &&& higher adj j) v :=
    has_and.mpr ⟨fa (hB hv), forward hp hinc ha hJ (hA hj) (hA (hB hv))
      (min'_lt_of_mem_erase_min' A h₁ hv)⟩
  have fc {v} (hv : v ∈ C) :
      has (higher adj i &&& higher adj j &&& higher adj k) v :=
    has_and.mpr ⟨fb (hC hv), forward hp hinc ha hJ (hA (hB hk))
      (hA (hB (hC hv))) (min'_lt_of_mem_erase_min' B h₂ hv)⟩
  have h := hc i
  unfold cliqueCheck at h
  dsimp only at h
  have test := walk_sound (walk_sound (walk_sound h (fa hj)) (fb hk)) (fc hl)
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have hd : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    apply no_has_zero v
    rw [← test.2]
    exact has_and.mpr ⟨fc (hD hv), forward hp hinc ha hJ (hA (hB (hC hl)))
      (hA (hB (hC (hD hv)))) (min'_lt_of_mem_erase_min' C h₃ hv)⟩
  refine ⟨by rw [hd, card_empty] at hd'; omega, lookup (quad i j k l), ?_⟩
  have hj' : J = insert i (insert j (insert k (insert l D))) := by
    rw [show insert l D = C from insert_erase hl,
      show insert k C = B from insert_erase hk,
      show insert j B = A from insert_erase hj,
      show insert i A = J from insert_erase hi]
  ext v
  rw [in_supp, ← has_mask hp, test.1, has_quad, hj', hd]
  simp [eq_comm]

theorem clique_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hc : ∀ i, cliqueCheck F adj lookup i = true) :
    (∀ J, clique p J → J.card ≤ 4) ∧
    (∀ J, clique p J → J.card = 4 → ∃ t, supp (p t) = J) := by
  refine ⟨?_, fun _ hJ h => (big_clique hp hinc ha hc hJ h.ge).2⟩
  intro J hJ
  rcases le_total J.card 4 with h | h
  · exact h
  · exact (big_clique hp hinc ha hc hJ h).1.le

end TensorFrontiers.TR10.Cubic.Graph
