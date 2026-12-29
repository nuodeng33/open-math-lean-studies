module

public import RankCompetition.TR05.JetClusterPrimaryLocal

/-!
Join the primary contributions on disjoint sets of right coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster

open Circuit

namespace Primary

variable {T : Type} {a b k : ℕ} {n : T → ℕ} (k) (Y : Label n ↪ Fin b)

def sector (t : T) : Region (Fin a) (Fin b) :=
  fun x y => x.val < k ∧ ∃ q : Fin (n t), Y ⟨t,q⟩ = y

theorem outer_in (X : Input n a) (s t : T) {p q : ℕ} (hp : p < n s) (hq : q < n t) :
    outer (dx (seed k Y X s) p) (dy (seed k Y X t) q) ∈ onGrid (sector k Y t) := by
  intro x y h
  change dx _ _ x * dy _ _ y = 0
  rw [left _ _ _ _ hp,right _ _ _ _ hq]
  by_cases hx : x.val < k
  · have hy : y ≠ Y ⟨t,⟨q,hq⟩⟩ := fun hy => h ⟨hx,_,hy.symm⟩
    simp [basisPoint,hy]
  · simp [hx]

theorem within (X : Input n a) (t : T) : columns k Y t X ≤ onGrid (sector k Y t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨_ | i,q⟩,rfl⟩
  · rw [packet,convolution]
    apply Submodule.sum_mem
    intro l hl
    have := mem_range.mp hl
    exact outer_in k Y X t t (by omega) (by omega)
  · exact outer_in k Y X _ _ i.val.2.isLt q.isLt

variable [Fintype T]

theorem combine {W : Space (Fin a) (Fin b)} (h : ∀ t, Stock W (load n t) (sector k Y t))
    (S : Finset T) : Stock W (∑ t ∈ S, load n t) (fun x y => ∃ t ∈ S, sector k Y t x y) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Stock.zero _ _
  | @insert t S ht ih =>
    rw [sum_insert ht]
    refine ((h t).join ih ?_).relax ?_
    · rintro _ _ ⟨_,q,rfl⟩ ⟨s,hs,_,p,he⟩
      have he' : s = t := congrArg Sigma.fst (Y.injective he)
      exact ht (he' ▸ hs)
    · rintro x y (h' | ⟨s,hs,h'⟩)
      · exact ⟨t,mem_insert_self ..,h'⟩
      · exact ⟨s,mem_insert_of_mem hs,h'⟩

end Primary

open Primary

theorem primary {T : Type} [Fintype T] {a b k o : ℕ} (n : T → ℕ)
    (hn : ∀ t, 0 < n t) (hk : k ≤ a) (hr : o+(∑ t,n t) ≤ b)
    (hm : ∀ t, (∑ s,n s)+1 ≤ k+n t) :
    ∃ z : T → Seed (Fin a) (Fin b), ∀ W : Space (Fin a) (Fin b),
      (∀ t p, p < n t → line (z t) p ∈ W) →
      (∀ s t, s ≠ t → ∀ p < n s, ∀ q < n t, outer (dx (z s) p) (dy (z t) q) ∈ W) →
      Stock W (∑ t, ((∑ s,n s)-n t+1)*n t)
        (fun x y => x.val < k ∧ o ≤ y.val ∧ y.val < o+∑ t,n t) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label n) ≤ Fintype.card (Fin (∑ t,n t)) by
      rw [label_card,Fintype.card_fin])
  let Y : Label n ↪ Fin b :=
    ⟨fun i => ⟨o+(e i).val,by have := (e i).isLt; omega⟩,by
      intro i j h
      apply e.injective
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  obtain ⟨X,hX⟩ := together Y hn hk hm
  refine ⟨seed k Y X,?_⟩
  intro W hline hmixed
  have hs (t : T) : Stock W (load n t) (sector k Y t) := by
    have hl : Primary.columns k Y t X ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨_ | i,q⟩,rfl⟩
      · exact hline t _ q.isLt
      · exact hmixed _ _ i.property _ i.val.2.isLt _ q.isLt
    obtain ⟨V,hv,hv'⟩ := smaller _ (hX t)
    exact ⟨V,hv.trans hl,hv',fun _ h => within k Y X t (hv h)⟩
  refine (combine k Y hs univ).relax ?_
  rintro x y ⟨t,_,hx,q,rfl⟩
  change x.val < k ∧ o ≤ o+(e ⟨t,q⟩).val ∧ o+(e ⟨t,q⟩).val < o+∑ t,n t
  exact ⟨hx,Nat.le_add_right ..,Nat.add_lt_add_left (e ⟨t,q⟩).isLt _⟩

end RankCompetition.TR05.Jet.Cluster
