module

public import RankCompetition.NR01.TransferSymbols
public import RankCompetition.NR01.TransferPairCount
public import RankCompetition.NR01.TransferUnit

/-! The block count after a possible identification of symbols. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}
  {D E : Finset (Fin r)} {α : Type*}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (s : Fin r → α) (e : Fin n → LiftVertices p)

def messages := univ.image fun j => hs.message s (e j)

lemma messages_single (hd : D ∈ S) : (restriction (hs.messages s e) D).card ≤ D.card := by
  have hh : restriction (hs.messages s e) D ⊆ D.image (fun i => ({i} : Finset (Fin r))) := by
    intro m hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi,hi'⟩ := hs.message_inter s (e j) hd
    exact mem_image.mpr ⟨i,hi,hi'.symm⟩
  exact (card_le_card hh).trans card_image_le

lemma messages_full (hd : D ∈ S) (he : E ∈ S) (hd' : D.card = 3) (he' : E.card = 3)
    (hf : 8 < (restriction (hs.messages s e) (D ∪ E)).card) :
    ∀ i ∈ D, ∀ j ∈ E, ∃ k, i ∈ hs.message s (e k) ∧ j ∈ hs.message s (e k) := by
  let f := fun ij : Fin r × Fin r => ({ij.1,ij.2} : Finset (Fin r))
  have hh : restriction (hs.messages s e) (D ∪ E) ⊆ (D ×ˢ E).image f := by
    intro m hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi,hi'⟩ := hs.message_inter s (e k) hd
    obtain ⟨j,hj,hj'⟩ := hs.message_inter s (e k) he
    refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
    rw [inter_union_distrib_left,hi',hj']
    simp [f]
  have eq := eq_of_subset_of_card_le hh (card_image_le.trans (by
    rw [card_product,hd',he'];omega))
  intro i hi j hj
  have hm : f (i,j) ∈ restriction (hs.messages s e) (D ∪ E) := by
    rw [eq]
    exact mem_image_of_mem _ (mem_product.mpr ⟨hi,hj⟩)
  obtain ⟨v,hv,eq⟩ := mem_image.mp hm
  obtain ⟨k,_,rfl⟩ := mem_image.mp hv
  have hsub : f (i,j) ⊆ hs.message s (e k) := eq ▸ inter_subset_left
  exact ⟨k,hsub (by simp [f]),hsub (by simp [f])⟩

def Separates (hs : SimplexBlocks p S) (s : Fin r → α) :=
  ∀ y z : LiftVertices p, deficit p y = 0 → deficit p z = 0 →
    hs.message s y = hs.message s z → p.project y.val = p.project z.val

def Incomplete (p : Pair n r) (S : Finset (Finset (Fin r))) (s : Fin r → α) :=
  ∀ D ∈ S, ∀ E ∈ S, D ≠ E → D.card = 3 → E.card = 3 →
    Set.InjOn s D → Set.InjOn s E →
    ¬(∀ i ∈ D, ∀ j ∈ E, ∃ y, deficit p y = 0 ∧ i ∉ act p y ∧ j ∉ act p y)

theorem lower_symbols (hn : 3 ≤ n) (hi : hs.Separates s) (hp : Incomplete p S s) :
    prediction n ≤ r := by
  obtain ⟨e,he⟩ := p.representatives hn
  have hz (j) : deficit p (e j) = 0 := deficit_zero (he j)
  have hinj : Function.Injective (fun j => hs.message s (e j)) := by
    intro i j h
    have hu := hi (e i) (e j) (hz i) (hz j) h
    rw [he,he] at hu
    exact root_inj n hu
  have hm : (hs.messages s e).card = n := by
    rw [messages,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hpair (D) (hd : D ∈ S) (E) (he : E ∈ S) (hne : D ≠ E)
      (hd' : D.card = 3) (he' : E.card = 3) :
      (restriction (hs.messages s e) (D ∪ E)).card ≤ 8 := by
    by_contra! hf
    have hu := hs.messages_full s e hd he hd' he' hf
    obtain ⟨a,ha⟩ := card_pos.mp (by rw [hd'];decide : 0 < D.card)
    obtain ⟨b,hb⟩ := card_pos.mp (by rw [he'];decide : 0 < E.card)
    have hd₀ (i) (hi : i ∈ D) : hs.canonical s i = i := by
      obtain ⟨_,ht,_⟩ := hu i hi b hb
      exact hs.message_fixed s ht
    have he₀ (j) (hj : j ∈ E) : hs.canonical s j = j := by
      obtain ⟨_,_,ht⟩ := hu a ha j hj
      exact hs.message_fixed s ht
    apply hp D hd E he hne hd' he' (hs.symbol_injective s hd hd₀) (hs.symbol_injective s he he₀)
    intro i hi j hj
    obtain ⟨k,hk,hk'⟩ := hu i hi j hj
    exact ⟨e k,hz k,hs.message_actual s hd hd₀ hi hk,hs.message_actual s he he₀ hj hk'⟩
  have h := restrictions_bound hs.partition (fun _ h => hs.messages_single s e h) hpair
  rw [hm,Fintype.card_fin] at h
  exact prediction_of_capacity hn h

end SimplexBlocks
end RankCompetition.NR01.Transfer
