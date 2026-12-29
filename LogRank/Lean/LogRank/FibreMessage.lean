module

public import LogRank.FibreQuery

/-! Column labels cost the position, the selected axis and at most one more axis. The full private word is never sent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {t : B → B} {j : Fin s} {i b : Fin q} {K : Type}
  {x₀ : X} {l : Z → X} {P : Plan (fun u z => g (j,u) z) a}

theorem by_message [Fintype K] [Fintype I] (R : I → K → Prop)
    (cover : ∀ k, ∃ i, R i k) (ht : Fintype.card I ≤ 2^d)
    (u : X → K → Bool)
    (h : ∀ i (A : Finset K), A.Nonempty → (∀ k ∈ A, R i k) →
      Computes (fun x (k : A) => u x k.val) c) :
    Computes u (d+c) := by
  let A i := univ.filter (R i)
  let GoodPart (S : Finset K) := ∃ i, ∀ k ∈ S, R i k
  have hl : Library GoodPart univ (Fintype.card I) := by
    refine ⟨univ.image A,card_image_le.trans_eq card_univ,?_,?_⟩
    · intro S hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact ⟨i,fun k hk => (mem_filter.mp hk).2⟩
    intro k _
    obtain ⟨i,hi⟩ := cover k
    exact ⟨A i,mem_image_of_mem _ (mem_univ i),mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply Computes.swap (f := Function.swap u)
  apply hl.compute ht
  rintro S ⟨i,hi⟩
  by_cases hs : S.Nonempty
  · exact (h i S hs hi).swap
  exact ⟨.leaf false,funext fun k => (hs ⟨k.val,k.property⟩).elim,Nat.zero_le _⟩

theorem rows [Fintype Z] (he : Includes f g e) (hc : Computes (Translates.change t g) c)
    (hl : Fintype.card Z ≤ 2^r) (hi : i ∉ P.still b)
    (hg : Good (P.palette x₀ l b) i) (y : K → Y) (hh : ∀ k, Located e t P i b (y k)) :
    Computes (fun z k => f (l z) (y k)) (1+height r+(c+1)) := by
  apply (extract_color _ hg).compute (by decide) (Periods.few hl) (Periods.select_cost r 1)
  rintro U ⟨v,hv⟩
  exact one_call he hc hi hv y hh

def indexCost (s q : ℕ) := height s + (height q + height q)

theorem index_bits (s q : ℕ) :
    Fintype.card (Fin s × Fin q × Fin q) ≤ 2^indexCost s q := by
  simp only [Fintype.card_prod,Fintype.card_fin,indexCost,pow_add]
  exact Nat.mul_le_mul (lt_two_height _).le (Nat.mul_le_mul (lt_two_height _).le
    (lt_two_height _).le)

end LogRank.Fibre
