import SymCostSparse

namespace SymCost

open Finset

variable {τ : Type*} {n t A B m r k b s : ℕ} {P : Finset (Fin n)}

theorem sparse_band (l : Finset τ) (P : Finset (Fin n)) (hA : #P=A+t) (hB : #Pᶜ=B+t)
    (hp : P.Nonempty)
    (x : τ → Vec n) (z : τ → ℚ) (E : τ → Finset (Fin n))
    (hx : ∀ a ∈ l, Bounded (x a))
    (he : ∀ a ∈ l, ∀ i ∉ E a, x a i = z a)
    (hz : ∀ a ∈ l, -1 ≤ z a ∧ z a ≤ 1)
    (hc : ∀ a ∈ l, #(E a) ≤ t)
    (h₁ : ∀ i ∈ P, (m:ℚ) ≤ ∑ a ∈ l, x a i)
    (h₂ : ∀ i ∈ Pᶜ, (m:ℚ) ≤ ∑ a ∈ l, -x a i) :
    Band t A B m #l := by
  have hplus := thin_rows l P m x z E (fun a ha i => (hx a ha i).2) he hz hc h₁
  have hminus := thin_rows l Pᶜ m (fun a i => -x a i) (fun a => -z a) E
    (fun a ha i => by linarith only [(hx a ha i).1])
    (fun a ha i hi => congrArg Neg.neg (he a ha i hi))
    (fun a ha => by constructor <;> linarith only [(hz a ha).1,(hz a ha).2]) hc h₂
  rw [hA,Nat.cast_add] at hplus
  rw [hB,Nat.cast_add,sum_neg_distrib] at hminus
  apply rounded_band (∑ a ∈ l, z a)
  · obtain ⟨i,hi⟩ := hp
    have h := (h₁ i hi).trans (sum_le_card_nsmul l (fun a => x a i) 1
      (fun a ha => (hx a ha i).2))
    rw [nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  · linarith only [hplus.1]
  · linarith only [hminus.1]
  intro p q hq hp'
  rw [← hA,← hB]
  apply count_sparse l P E hc
  · intro i hi
    have hh : (p:ℚ) < (#(l.filter (fun a => i ∈ E a)):ℚ) := by
      linarith only [hplus.2 i hi,hq]
    exact_mod_cast (show p < _ by exact_mod_cast hh)
  · intro i hi
    have hh : (q:ℚ) < (#(l.filter (fun a => i ∈ E a)):ℚ) := by
      linarith only [hminus.2 i hi,hp']
    exact_mod_cast (show q < _ by exact_mod_cast hh)

theorem many_necessary (ht : Threshold n t b) (hA : #P=A+t) (hB : #Pᶜ=B+t)
    (ha : 0<A) (hs : s ≤ r) (hw : Supplies b P r s k) :
    Band t A B (r-s) (k-s) := by
  have hn : t < n := by
    have h := card_le_univ P
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨lo,hi,hl,hh,hlim,hk,he⟩ := hw
  have hrow (a : Fin lo.length) := hl _ (lo.get_mem a)
  choose z E hdata using fun a => thin ht hn (hrow a)
  apply band_shrink hs hlim hk
  rw [← Fintype.card_fin lo.length,← card_univ]
  refine sparse_band univ P hA hB (card_pos.mp (by omega)) lo.get z E
    (fun a _ => (hrow a).1) (fun a _ => (hdata a).2.2.2)
    (fun a _ => ⟨(hdata a).1,(hdata a).2.1⟩) (fun a _ => (hdata a).2.2.1) ?_ ?_
  · intro i hiP
    have h₂ := he i
    rw [ite_eq_left hiP] at h₂
    rw [← cost_entries,Nat.cast_sub (hlim.trans hs)]
    linarith only [h₂,(score_limits hi hh i).2]
  · intro i hiP
    have h₂ := he i
    rw [ite_eq_right (mem_compl.mp hiP)] at h₂
    rw [sum_neg_distrib,← cost_entries,Nat.cast_sub (hlim.trans hs)]
    linarith only [h₂,(score_limits hi hh i).1]

end SymCost
