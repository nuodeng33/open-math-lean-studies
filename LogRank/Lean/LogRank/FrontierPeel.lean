module

public import LogRank.PanelFlags
public import LogRank.FrontierSample

/-! Extract strips at different prices in the same run, accounting separately for each price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


def Offers (P : I → Finset X → Prop) (K : I → ℕ) :=
  ∀ S : Finset X, S.Nonempty → ∃ i, ∃ T ⊆ S, S.card ≤ K i*T.card ∧ P i T

variable {P : I → Finset X → Prop} {K : I → ℕ}

theorem Offers.phase (ho : Offers P K) (S : Finset X) (h : 0 < L) :
    ∃ R ⊆ S, R.card < L ∧ ∃ F : I → Finset (Finset X),
      (∀ i, L*(F i).card ≤ K i*S.card ∧ ∀ T ∈ F i, P i T) ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ i, ∃ T ∈ F i, x ∈ T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card < L
    · exact ⟨S,Subset.rfl,hs,fun _ => ∅,by simp,fun _ hx => Or.inl hx⟩
    obtain ⟨j,T,ht,hc,hp⟩ := ho S (card_pos.mp (h.trans_le (by omega)))
    have hq := card_sdiff_add_card_eq_card ht
    have hh : 0 < T.card := Nat.pos_of_mul_pos_left (h.trans_le ((le_of_not_gt hs).trans hc))
    obtain ⟨R,hr,hm,F,hf,hx⟩ := ih (S \ T)
      (show S \ T ⊂ S from ⟨sdiff_subset,fun hh' => by have := card_le_card hh';omega⟩)
    refine ⟨R,hr.trans sdiff_subset,hm,fun i => if i = j then insert T (F i) else F i,?_,?_⟩
    · intro i
      obtain ⟨hw,he⟩ := hf i
      by_cases ha : i = j
      · subst i
        simp only [ite_true]
        refine ⟨(Nat.mul_le_mul_left _ (card_insert_le ..)).trans ?_,fun W hW => ?_⟩
        · rw [Nat.mul_succ,← hq,mul_add]
          exact Nat.add_le_add hw ((le_of_not_gt hs).trans hc)
        rcases mem_insert.mp hW with rfl|hh'
        · exact hp
        exact he _ hh'
      simp only [ite_eq_right ha]
      exact ⟨hw.trans (Nat.mul_le_mul_left _ (by omega)),he⟩
    intro x hxs
    by_cases hxt : x ∈ T
    · exact Or.inr ⟨j,T,by simp,hxt⟩
    rcases hx x (mem_sdiff.mpr ⟨hxs,hxt⟩) with hu|⟨i,U,hi,hu⟩
    · exact Or.inl hu
    exact Or.inr ⟨i,U,by
      by_cases hv : i = j
      · subst i;simpa only [ite_true] using (mem_insert_of_mem hi : U ∈ insert T (F j))
      simpa only [ite_eq_right hv] using hi,hu⟩

end LogRank.Frontier
