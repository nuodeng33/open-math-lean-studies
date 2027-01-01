import PgKernel

namespace Crown
open Equiv Equiv.Perm

variable {A B S : Type} [DecidableEq A] [Group S] [Fintype S] [IsSimpleGroup S]
  [Fintype B] [DecidableEq B]

theorem outside_all {G : Subgroup (Perm (A × B))} {π : S →* Perm A}
    (ht : ∀ s, ∃ g ∈ G, Lifts (π s) g)
    (hs : Fintype.card (Perm B) < Fintype.card S)
    (U : Finset A) (hU : ∀ i ∈ U, ∀ s, π s i = i) :
    ∀ s, ∃ g ∈ G, Lifts (π s) g ∧ Rest g U := by
  induction U using Finset.induction_on with
  | empty =>
    intro s
    obtain ⟨g,hg,h⟩ := ht s
    exact ⟨g,hg,h,fun x hx => False.elim (Finset.notMem_empty _ hx)⟩
  | @insert i U _ ih =>
    have hi : ∀ s, π s i = i := hU _ (Finset.mem_insert_self _ _)
    have hu : ∀ j ∈ U, ∀ s, π s j = j := fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have := pool_normal hU ht
    have eq : pool G π (insert i U) = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left (outside_step (ih hu) hi hs)
    intro s
    show s ∈ pool G π (insert i U)
    rw [eq]
    exact Subgroup.mem_top s

variable [Fintype A]

theorem more_even (ha : 5 ≤ Fintype.card A) (hb : Fintype.card B < Fintype.card A) :
    Fintype.card (Perm B) < Fintype.card (alternatingGroup A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hh := nat_card_alternatingGroup (α := A)
  simp only [Nat.card_eq_fintype_card] at hh
  rw [Fintype.card_perm, hh]
  generalize Fintype.card A = n at *
  cases n with
  | zero => omega
  | succ n =>
    have hp := Nat.factorial_pos n
    have hmul := Nat.mul_le_mul_right n.factorial (show 5 ≤ n+1 from ha)
    have h := Nat.factorial_le (Nat.le_of_lt_succ hb)
    rw [Nat.factorial_succ]
    omega

theorem localize {G : Subgroup (Perm (A × B))} (hG : Full G) {W : Finset A}
    (hw : 5 ≤ W.card) (hb : Fintype.card B < W.card)
    (s : alternatingGroup W) :
    ∃ g ∈ G, Lifts (ofSubtype (s : Perm W)) g ∧ Rest g Wᶜ := by
  have := alternatingGroup.isSimpleGroup (α := W)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hw)
  let π : alternatingGroup W →* Perm A := ofSubtype.comp (alternatingGroup W).subtype
  have all : ∀ t, ∃ g ∈ G, Lifts (π t) g := by
    intro t
    apply hG
    rw [mem_alternatingGroup]
    exact (sign_ofSubtype _).trans (mem_alternatingGroup.mp t.property)
  apply outside_all (π := π) all _ Wᶜ _ s
  · exact more_even (by simpa) (by simpa)
  · intro i hi t
    exact ofSubtype_apply_of_not_mem _ (Finset.mem_compl.mp hi)

end Crown
