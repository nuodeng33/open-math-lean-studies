module

public import LogRank.CondenseRoom

/-! Cap the ambient rank of a resistant restriction using a full minor when necessary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Subtable

theorem refuses {F : Fin (2^(c+1)) → Fin (2^(c+1)) → Bool}
    (hr : (commMatrix F).rank = 2^(c+1)) : ¬ Major F c := by
  obtain ⟨R,C,ha,hb,h⟩ := Polar.corner (commMatrix F)
  rw [hr] at ha hb
  have hu : R = univ := Finset.eq_univ_of_card _ (by simpa using ha)
  have hv : C = univ := Finset.eq_univ_of_card _ (by simpa using hb)
  subst R C
  rintro ⟨A,B,hA,hB,P,hp,he⟩
  have hc : Computes (cut F A B) c := by
    obtain ⟨Q,hq,hh⟩ := pull_protocol P (Subtype.val : A → _) (Subtype.val : B → _)
    exact ⟨Q,funext fun i => funext fun j =>
      (hh i j).trans (he i i.property j j.property),hq.trans_le hp⟩
  have ht : A.card+B.card ≤ (commMatrix F).rank+2^c :=
    (h A B (subset_univ A) (subset_univ B)).trans (Nat.add_le_add_left hc.rank_le _)
  rw [Fintype.card_fin] at hA hB
  rw [hr] at ht
  have hsucc := pow_succ (2 : ℕ) c
  have := Nat.two_pow_pos c
  omega

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem resist (hh : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (a : I ↪ X) (e : J ↪ Y),
      let F := fun i j => f (a i) (e j)
      (commMatrix F).rank ≤ 2^(c+1) ∧ ¬ Major F c := by
  by_cases he : 2^(c+1) ≤ (commMatrix f).rank
  · obtain ⟨a,e,h⟩ := Evasive.minor he
    let : Nonempty (Fin (2^(c+1))) := ⟨⟨0,Nat.two_pow_pos _⟩⟩
    exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,a,e,h.le,refuses h⟩
  obtain ⟨U,V,hu,hv,hn⟩ := missing hh
  exact ⟨↥U,↥V,inferInstance,inferInstance,hu.to_subtype,hv.to_subtype,
    Function.Embedding.subtype _, Function.Embedding.subtype _,
    (rank_pullInputs f _ _).trans (le_of_not_ge he),hn⟩

end LogRank.Condense
