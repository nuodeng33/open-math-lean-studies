import PgClear

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [DecidableEq A]

def tri (a b c : A) : Perm A := swap a b * swap b c

theorem tri_at {a b c : A} (hab : a ≠ b) (hac : a ≠ c) :
    tri a b c a = b := by
  rw [tri, mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left]

theorem tri_mem [Fintype A] {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) :
    tri a b c ∈ alternatingGroup A := by
  rw [mem_alternatingGroup,tri,map_mul,sign_swap hab,sign_swap hbc]
  simp

theorem movable [Fintype A] (ha : 5 ≤ Fintype.card A) (i j : A) (hij : i ≠ j) :
    ∃ s : alternatingGroup A, (s : Perm A) i = j := by
  have h : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨k,hk,hkj⟩ := Finset.exists_mem_ne h j
  have hki := (Finset.mem_erase.mp hk).1
  exact ⟨⟨tri i j k, tri_mem hij hkj.symm⟩,tri_at hij hki.symm⟩

variable [Fintype A] [Fintype B] [DecidableEq B]
  {G : Subgroup (Perm (A × B))}

def Shift (G : Subgroup (Perm (A × B))) (W : Finset A) (i j : A) (R : Perm B) : Prop :=
  ∃ (g : Perm (A × B)) (s : Perm A),
    g ∈ G ∧ Lifts s g ∧ Rest g Wᶜ ∧ s i = j ∧ ∀ b, g (i,b) = (j, R b)

theorem pick_row (hG : Full G) {W : Finset A}
    (hw : 5 ≤ W.card) (hb : Fintype.card B < W.card)
    {i j : A} (hi : i ∈ W) (hj : j ∈ W) (hij : i ≠ j) :
    ∃ R : Perm B, Shift G W i j R := by
  obtain ⟨s,hs⟩ := movable (A := W) (by simpa) ⟨i,hi⟩ ⟨j,hj⟩
    (fun e => hij (congrArg Subtype.val e))
  obtain ⟨g,hg,gs,gr⟩ := localize hG hw hb s
  have eq : ofSubtype (s : Perm W) i = j := by
    rw [ofSubtype_apply_of_mem _ hi,hs]
  refine ⟨ferry gs i,g,_,hg,gs,gr,eq,?_⟩
  intro b
  rw [lift_at gs,eq]

end Crown
