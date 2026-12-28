import CycleChoice

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {A : Type} (F : A → Modes r)

/-- Compare a fixed pair (spectrum, normalized weights) to all spectra
and all normalized weights independently at each budget. -/
def optimal (m b N : ℕ) (x : A × Profile r) (i : Fin N) : Prop :=
  ∀ (z : A × Profile r) c, Pay (F z.1) m z.2 (b+i.val) c →
    Pay (F x.1) m x.2 (b+i.val) c

def coversAll (N j : ℕ) : Prop :=
  N ≤ j ∨ ∃ a d, 0 < d ∧ d ≤ j ∧ Returns (F a) d

theorem local_iff (hr : 2 ≤ r) (hm : r ≤ m) (x : A × Profile r) (i : Fin N) :
    optimal F m b N x i ↔ Best (F x.1) m x.2 (b+i.val) := by
  refine ⟨fun h z c he => h (x.1,z) c he,?_⟩
  intro h z c he
  have hw := (clears_iff _ hr hm _ _).mpr ((best_iff _ hr hm _ _).mp h)
  exact more _ (by omega) hw (least _ hr hm he)

theorem family_cover [Nonempty A] (hr : 2 ≤ r) (hm : r ≤ m) (b N j : ℕ) (hj : 0 < j) :
    Covers (optimal F m b N) j ↔ coversAll F N j := by
  constructor
  · rintro ⟨T,_,hc,h⟩
    by_cases hn : N ≤ j
    · exact Or.inl hn
    right
    have h' (i : Fin (j+1)) : ∃ x ∈ T, Best (F x.1) m x.2 (b+i.val) := by
      let i' : Fin N := ⟨i.val,by omega⟩
      obtain ⟨x,hx,he⟩ := h i'
      exact ⟨x,hx,(local_iff F hr hm x i').mp he⟩
    choose X hx hbest using h'
    have hn' : ¬Function.Injective X := by
      intro hi
      have hsub : univ.image X ⊆ T := by
        intro x hmem
        obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
        exact hx i
      have he := (card_le_card hsub).trans hc
      rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at he
      omega
    have hit (i k : Fin (j+1)) (hl : i.val < k.val) (e : X i = X k) :
        ∃ a d, 0 < d ∧ d ≤ j ∧ Returns (F a) d := by
      refine ⟨(X i).1,k.val-i.val,by omega,by omega,?_⟩
      apply (price_again _ hr hm _ (hbest i) _).mp
      rw [e,show b+i.val+(k.val-i.val)=b+k.val by omega]
      exact hbest k
    unfold Function.Injective at hn'
    push Not at hn'
    obtain ⟨i,k,e,hne⟩ := hn'
    have hne' : i.val ≠ k.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with ht|ht
    · exact hit i k ht e
    exact hit k i ht e.symm
  intro h
  have chooseA : ∃ a, enough (F a) N j := by
    rcases h with hn|⟨a,d,hp,hl,he⟩
    · exact ⟨Classical.arbitrary A,Or.inl hn⟩
    exact ⟨a,Or.inr ⟨d,hp,hl,he⟩⟩
  obtain ⟨a,ha⟩ := chooseA
  obtain ⟨T,ht,hc,he⟩ := (classify (F a) hr hm b N j hj).mpr ha
  refine ⟨T.image (fun x => (a,x)),ht.image _,card_image_le.trans hc,?_⟩
  intro i
  obtain ⟨x,hx,h'⟩ := he i
  exact ⟨(a,x), mem_image_of_mem _ hx,(local_iff F hr hm _ i).mpr h'⟩

end Renewal
end SpectralMenu
end
