module

public import LogRank.Messages

/-!
The Aho–Ullman–Yannakakis two-cover simulation.
The invariant only tracks the remaining zero certificates. A transcript
need not describe the entire current product domain.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture

variable {X Y I J Z : Type} {f : X → Y → Bool}

private theorem find_move (ok : Z → J → Prop) :
    ∃ msg : Z → Option J, (∀ z j, msg z = some j → ok z j) ∧
      ∀ z, msg z = none → ∀ j, ¬ok z j := by
  classical
  let m (z : Z) := if h : ∃ j, ok z j then some h.choose else none
  refine ⟨m, fun z j hj => ?_, fun z hn j hj => ?_⟩
  · unfold m at hj
    split at hj
    next h => exact Option.some.inj hj ▸ h.choose_spec
    next => contradiction
  · simp [m, show ∃ j, ok z j from ⟨j, hj⟩] at hn

private def live (s : Finset I) (A : I → Set X) (B : I → Set Y) (x : X) (y : Y) : Prop :=
  ∃ i ∈ s, x ∈ A i ∧ y ∈ B i

private theorem half_branches (A : I → Set X) (B : I → Set Y)
    (s : Finset I) (t d : ℕ) (hs : s.card < 2 ^ (t + 1))
    (step : ∀ u : Finset I, u.card < 2 ^ t → ∃ P : Protocol X Y, P.depth ≤ d ∧
      ∀ x y, (f x y = false → live u A B x y) → P.eval x y = f x y)
    (R : J → Finset I) :
    ∃ P : J → Protocol X Y, (∀ j, (P j).depth ≤ d) ∧
      ∀ j, 2 * (R j).card ≤ s.card →
        ∀ x y, (f x y = false → live (R j) A B x y) → (P j).eval x y = f x y := by
  classical
  let cut (j : J) := if 2 * (R j).card ≤ s.card then R j else ∅
  have hcut (j : J) : (cut j).card < 2 ^ t := by
    unfold cut
    split
    · rw [pow_succ] at hs
      omega
    · simp
  choose p hp he using fun j => step (cut j) (hcut j)
  exact ⟨p, hp, fun j hj => by simpa only [cut, ite_eq_left hj] using he j⟩

private theorem half_protocol {n k h : ℕ}
    (A : Fin n → Set X) (B : Fin n → Set Y) (C : Fin k → Set X) (D : Fin k → Set Y)
    (h₀ : ∀ x y, f x y = false ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (h₁ : ∀ x y, f x y = true ↔ ∃ j, x ∈ C j ∧ y ∈ D j)
    (hc : k + 1 ≤ 2 ^ h) (t : ℕ) (s : Finset (Fin n)) (hs : s.card < 2 ^ t) :
    ∃ P : Protocol X Y, P.depth ≤ (h + h) * t ∧
      ∀ x y, (f x y = false → live s A B x y) → P.eval x y = f x y := by
  classical
  induction t generalizing s with
  | zero =>
    have hcard : s.card = 0 := by simpa using hs
    refine ⟨.leaf true, Nat.zero_le _, fun x y hxy => ?_⟩
    cases hv : f x y with
    | true => rfl
    | false =>
      obtain ⟨i, hi, _⟩ := hxy hv
      simp [Finset.card_eq_zero.mp hcard] at hi
  | succ t ih =>
    let L (j : Fin k) := s.filter fun i => ∃ x, x ∈ A i ∧ x ∈ C j
    let R (j : Fin k) := s.filter fun i => ∃ y, y ∈ B i ∧ y ∈ D j
    have small (j : Fin k) : 2 * (L j).card ≤ s.card ∨ 2 * (R j).card ≤ s.card := by
      have dis : Disjoint (L j) (R j) := by
        refine Finset.disjoint_left.mpr fun i hi hj => ?_
        obtain ⟨x, hx, hc'⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨y, hy, hd'⟩ := (Finset.mem_filter.mp hj).2
        exact Bool.false_ne_true (((h₀ x y).mpr ⟨i, hx, hy⟩).symm.trans
          ((h₁ x y).mpr ⟨j, hc', hd'⟩))
      have hsize : (L j ∪ R j).card ≤ s.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint dis] at hsize
      omega
    obtain ⟨l, hl, hl'⟩ := find_move fun x j => x ∈ C j ∧ 2 * (L j).card ≤ s.card
    obtain ⟨r, hr, hr'⟩ := find_move fun y j => y ∈ D j ∧ 2 * (R j).card ≤ s.card
    obtain ⟨PL, bl, el⟩ := half_branches A B s t _ hs ih L
    obtain ⟨PR, br, er⟩ := half_branches A B s t _ hs ih R
    have bits : Fintype.card (Option (Fin k)) ≤ 2 ^ h := by simpa using hc
    obtain ⟨Q, bq, eq⟩ := sendRight bits r
      (fun j => j.elim (Protocol.leaf false) PR) (d := (h + h) * t)
      (by rintro (_|j); exact Nat.zero_le _; exact br j)
    obtain ⟨P, bp, ep⟩ := sendLeft bits l
      (fun j => j.elim Q PL) (d := h + (h + h) * t)
      (by rintro (_|j); exact bq; exact (bl j).trans (Nat.le_add_left _ _))
    refine ⟨P, by rw [Nat.mul_succ]; omega, fun x y hxy => ?_⟩
    rw [ep]
    cases hx : l x with
    | some j =>
      obtain ⟨hxj, hj⟩ := hl x j hx
      apply el j hj
      intro hfalse
      obtain ⟨i, hi, hxi, hyi⟩ := hxy hfalse
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, x, hxi, hxj⟩, hxi, hyi⟩
    | none =>
      change Q.eval x y = f x y
      rw [eq]
      cases hy : r y with
      | some j =>
        obtain ⟨hyj, hj⟩ := hr y j hy
        apply er j hj
        intro hfalse
        obtain ⟨i, hi, hxi, hyi⟩ := hxy hfalse
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, y, hyi, hyj⟩, hxi, hyi⟩
      | none =>
        cases hv : f x y with
        | false => rfl
        | true =>
          obtain ⟨j, hxj, hyj⟩ := (h₁ x y).mp hv
          exact ((small j).elim (fun hlc => hl' x hx j ⟨hxj, hlc⟩)
            (fun hrc => hr' y hy j ⟨hyj, hrc⟩)).elim

/-- From arbitrary overlapping covers of both colors to a worst-case bit bound. -/
theorem computes_of_covers {n k t h : ℕ} (h₀ : Covers f false n) (h₁ : Covers f true k)
    (ht : n < 2 ^ t) (hh : k < 2 ^ h) : Computes f ((h + h) * t) := by
  obtain ⟨A, B, hA⟩ := h₀
  obtain ⟨C, D, hC⟩ := h₁
  obtain ⟨P, hd, he⟩ := half_protocol A B C D hA hC (Nat.succ_le_of_lt hh)
    t Finset.univ (by simpa using ht)
  refine ⟨P, funext fun x => funext fun y => he x y fun hz => ?_, hd⟩
  obtain ⟨i, hx, hy⟩ := (hA x y).mp hz
  exact ⟨i, Finset.mem_univ _, hx, hy⟩

end LogRank
