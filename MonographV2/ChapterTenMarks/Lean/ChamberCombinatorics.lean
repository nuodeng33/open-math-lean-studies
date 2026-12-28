import ChamberModel
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Chapter10.WeakJacobian.Paper.Pert.ChamberCombinatorics
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unnecessarySeqFocus false
def pairLabels : Finset (Finset (Fin 7)) := (univ : Finset (Fin 7)).powersetCard 2
def tripleLabels : Finset (Finset (Fin 7)) := (univ : Finset (Fin 7)).powersetCard 3
def quadrupleLabels : Finset (Finset (Fin 7)) := (univ : Finset (Fin 7)).powersetCard 4
theorem pairLabels_card : pairLabels.card=21 := by
  norm_num [pairLabels,card_powersetCard] ; decide +kernel
theorem tripleLabels_card : tripleLabels.card=35 := by
  norm_num [tripleLabels,card_powersetCard] ; decide +kernel
theorem quadrupleLabels_card : quadrupleLabels.card=35 := by
  norm_num [quadrupleLabels,card_powersetCard] ; decide +kernel

variable {W : Type*} [DecidableEq W]
def fiber (p : Finset (Fin 7) → W) (w : W) := pairLabels.filter (fun q => p q=w)
def labels (p : Finset (Fin 7) → W) (w : W) : Finset (Fin 7) := (fiber p w).biUnion id
def spaces (p : Finset (Fin 7) → W) := pairLabels.image p

theorem fibers_cliques (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (w : W) (hw : w ∈ spaces p) :
    fiber p w = (labels p w).powersetCard 2 := by
  ext q
  constructor
  · intro hq
    have hq' := mem_filter.mp hq
    exact mem_powersetCard.mpr ⟨fun a ha => mem_biUnion.mpr ⟨q,hq,ha⟩,
      (mem_powersetCard.mp hq'.1).2⟩
  · intro hq
    obtain ⟨hq1,hq2⟩ := mem_powersetCard.mp hq
    have he : q ∈ pairLabels := mem_powersetCard.mpr ⟨subset_univ _,hq2⟩
    exact mem_filter.mpr ⟨he,h w hw q he hq1⟩

theorem fiber_card (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (w : W) (hw : w ∈ spaces p) :
    (fiber p w).card=(labels p w).card.choose 2 := by
  rw [fibers_cliques p h w hw,card_powersetCard]

theorem different_space_labels (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (v w : W) (hv : v ∈ spaces p) (hw : w ∈ spaces p) (hne : v ≠ w) :
    ((labels p v) ∩ (labels p w)).card≤1 := by
  by_contra! hn
  obtain ⟨q,hq,hqcard⟩ := exists_subset_card_eq (show 2 ≤ ((labels p v) ∩ (labels p w)).card from hn)
  have hmem : q ∈ pairLabels := mem_powersetCard.mpr ⟨subset_univ _,hqcard⟩
  exact hne ((h v hv q hmem (hq.trans inter_subset_left)).symm.trans
    (h w hw q hmem (hq.trans inter_subset_right)))

theorem count_identity (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hs : ∀ w ∈ spaces p, (labels p w).card=2 ∨ (labels p w).card=3 ∨
       (labels p w).card=4 ∨ (labels p w).card=7) :
    (spaces p).card + 2*((spaces p).filter (fun w => (labels p w).card=3)).card +
      5*((spaces p).filter (fun w => (labels p w).card=4)).card +
      20*((spaces p).filter (fun w => (labels p w).card=7)).card = 21 := by
  have hmap : Set.MapsTo p ↑pairLabels ↑(spaces p) := fun q hq => mem_image_of_mem p hq
  have hf := card_eq_sum_card_fiberwise hmap
  change pairLabels.card=∑ w ∈ spaces p,(fiber p w).card at hf
  rw [pairLabels_card] at hf
  have he : (∑ w ∈ spaces p,(fiber p w).card) =
    ∑ w ∈ spaces p, (1+(if (labels p w).card=3 then 2 else 0)+
        (if (labels p w).card=4 then 5 else 0)+(if (labels p w).card=7 then 20 else 0)) := by
    apply sum_congr rfl
    intro w hw
    rw [fiber_card p h w hw]
    rcases hs w hw with q|q|q|q <;> norm_num [q] <;> decide +kernel
  rw [he, sum_add_distrib,sum_add_distrib,sum_add_distrib,←card_eq_sum_ones] at hf
  have hg (k c : ℕ) :
      (∑ w ∈ spaces p, if (labels p w).card=k then c else 0) =
        c*((spaces p).filter (fun w => (labels p w).card=k)).card := by
    rw [card_filter,mul_sum]
    apply sum_congr rfl
    intro w hw
    split <;> simp_all
  rw [hg 3 2,hg 4 5,hg 7 20] at hf
  exact hf.symm

theorem allowed_count (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hs : ∀ w ∈ spaces p, (labels p w).card=2 ∨ (labels p w).card=3 ∨
       (labels p w).card=4 ∨ (labels p w).card=7)
    (ht : ((spaces p).filter (fun w => (labels p w).card=7)).card=0 →
       (((spaces p).filter (fun w => (labels p w).card=4)).card=0 ∧
        ((spaces p).filter (fun w => (labels p w).card=3)).card≤2) ∨
       (((spaces p).filter (fun w => (labels p w).card=4)).card=1 ∧
        ((spaces p).filter (fun w => (labels p w).card=3)).card=0)) :
    (spaces p).card=1 ∨ (spaces p).card=16 ∨ (spaces p).card=17 ∨
      (spaces p).card=19 ∨ (spaces p).card=21 := by
  have he := count_identity p h hs
  let z := ((spaces p).filter (fun w => (labels p w).card=7)).card
  have hz : z ≤ (spaces p).card := card_filter_le _ _
  change (spaces p).card+2*((spaces p).filter (fun w => (labels p w).card=3)).card+
    5*((spaces p).filter (fun w => (labels p w).card=4)).card+20*z=21 at he
  by_cases h0 : z=0
  · rcases ht h0 with ⟨ha,hb⟩|⟨ha,hb⟩ <;> omega
  · omega

theorem graph_arithmetic :
    let pairIntersections := tripleLabels.card.choose 2
    let quadIntersections := quadrupleLabels.card * (4:ℕ).choose 2
    let ordinary := pairIntersections-quadIntersections
    let V := 2*quadrupleLabels.card + 2*ordinary
    let E := (2*quadrupleLabels.card*8+2*ordinary*4)/2
    V=840 ∧ E=1820 ∧ 2+E-V=982 := by
  norm_num [tripleLabels_card,quadrupleLabels_card] ; decide +kernel

#print axioms different_space_labels
#print axioms count_identity
#print axioms allowed_count
#print axioms graph_arithmetic
end
end Chapter10.WeakJacobian.Paper.Pert.ChamberCombinatorics

namespace Chapter10.WeakJacobian.Paper.Pert.ChamberCombinatorics
open Finset
noncomputable section

variable {W : Type*} [DecidableEq W]
def activeTriple (p : Finset (Fin 7) → W) (t : Finset (Fin 7)) : Prop :=
  t.card=3 ∧ ∃ w ∈ spaces p, t ⊆ labels p w

theorem two_quad_triples {A : Finset (Fin 7)} (hA : A.card=4) :
    ∃ a b : Finset (Fin 7), a.card=3 ∧ b.card=3 ∧ a ⊆ A ∧ b ⊆ A ∧ a ≠ b ∧ a∪b=A := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < A.card)
  refine ⟨A.erase i,A.erase j,?_,?_,erase_subset _ _,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem hi,hA]
  · rw [card_erase_of_mem hj,hA]
  · intro e
    have hmem : i ∈ A.erase j := mem_erase.mpr ⟨hij,hi⟩
    rw [←e] at hmem
    exact (notMem_erase i A) hmem
  · ext k
    simp only [mem_union,mem_erase]
    constructor
    · rintro (⟨_,hk⟩|⟨_,hk⟩) <;> exact hk
    · intro hk
      by_cases eq : k=i
      · exact Or.inr ⟨by rwa [eq],hk⟩
      · exact Or.inl ⟨eq,hk⟩

theorem ht_of_wall_constraint (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hwalls : ∀ a b c : Finset (Fin 7), activeTriple p a → activeTriple p b → activeTriple p c →
       a≠b → a≠c → b≠c → (a∪b∪c).card≤4) :
       (((spaces p).filter (fun w => (labels p w).card=4)).card=0 ∧
        ((spaces p).filter (fun w => (labels p w).card=3)).card≤2) ∨
       (((spaces p).filter (fun w => (labels p w).card=4)).card=1 ∧
        ((spaces p).filter (fun w => (labels p w).card=3)).card=0) := by
  let T := (spaces p).filter (fun w => (labels p w).card=3)
  let Q := (spaces p).filter (fun w => (labels p w).card=4)
  have triple_bound : T.card≤2 := by
    by_contra! hh
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hh
    obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
    have hd (v w : W) (hv : v ∈ spaces p) (hw : w ∈ spaces p) (hv3 : (labels p v).card=3) (hn : v≠w) :
        labels p v ≠ labels p w := by
      intro he
      have hi := different_space_labels p h v w hv hw hn
      rw [←he, inter_self,hv3] at hi
      omega
    have bound := hwalls (labels p a) (labels p b) (labels p c)
      ⟨ha2,a,ha1,Subset.rfl⟩ ⟨hb2,b,hb1,Subset.rfl⟩ ⟨hc2,c,hc1,Subset.rfl⟩
      (hd a b ha1 hb1 ha2 hab) (hd a c ha1 hc1 ha2 hac) (hd b c hb1 hc1 hb2 hbc)
    have hint := different_space_labels p h a b ha1 hb1 hab
    have hu := card_union_add_card_inter (labels p a) (labels p b)
    have hsub := card_le_card (subset_union_left (s₁:=labels p a∪labels p b) (s₂:=labels p c))
    omega
  by_cases hQ : Q.card=0
  · exact Or.inl ⟨hQ,triple_bound⟩
  · obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hQ)
    obtain ⟨hq1,hq4⟩ := mem_filter.mp hq
    have excludes (w : W) (hw : w ∈ spaces p) (hne : q≠w) (hcard : 3 ≤ (labels p w).card) : False := by
      obtain ⟨a,b,ha,hb,haq,hbq,hab,hu⟩ := two_quad_triples hq4
      obtain ⟨c,hcw,hc⟩ := exists_subset_card_eq hcard
      have hi := different_space_labels p h q w hq1 hw hne
      have hi' : ((labels p q) ∩ c).card≤1 :=
        (card_le_card (inter_subset_inter Subset.rfl hcw)).trans hi
      have hca : a ≠ c := by
        intro he
        have e : (labels p q) ∩ c = c := inter_eq_right.mpr (he ▸ haq)
        rw [e,hc] at hi'; omega
      have hcb : b ≠ c := by
        intro he
        have e : (labels p q) ∩ c = c := inter_eq_right.mpr (he ▸ hbq)
        rw [e,hc] at hi'; omega
      have bound := hwalls a b c ⟨ha,q,hq1,haq⟩ ⟨hb,q,hq1,hbq⟩ ⟨hc,w,hw,hcw⟩ hab hca hcb
      rw [hu] at bound
      have hh := card_union_add_card_inter (labels p q) c
      omega
    have hQc : Q.card≤1 := card_le_one.mpr fun a ha b hb => by
      have hqa : q=a := by
        by_contra! hn
        exact excludes a (mem_filter.mp ha).1 hn (by have := (mem_filter.mp ha).2; omega)
      have hqb : q=b := by
        by_contra! hn
        exact excludes b (mem_filter.mp hb).1 hn (by have := (mem_filter.mp hb).2; omega)
      exact hqa.symm.trans hqb
    have hTc : T.card=0 := by
      by_contra! he
      obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      obtain ⟨hw1,hw3⟩ := mem_filter.mp hw
      have hn : q≠w := by intro h; rw [h] at hq4; omega
      exact excludes w hw1 hn (by omega)
    exact Or.inr ⟨Nat.le_antisymm hQc (Nat.pos_of_ne_zero hQ),hTc⟩

theorem noncentral_space_count (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hs : ∀ w ∈ spaces p, (labels p w).card=2 ∨ (labels p w).card=3 ∨
       (labels p w).card=4 ∨ (labels p w).card=7)
    (hwalls : ∀ a b c : Finset (Fin 7), activeTriple p a → activeTriple p b → activeTriple p c →
       a≠b → a≠c → b≠c → (a∪b∪c).card≤4) :
    (spaces p).card=1 ∨ (spaces p).card=16 ∨ (spaces p).card=17 ∨
      (spaces p).card=19 ∨ (spaces p).card=21 :=
  allowed_count p h hs (fun _ => ht_of_wall_constraint p h hwalls)

#print axioms ht_of_wall_constraint
#print axioms noncentral_space_count
end
end Chapter10.WeakJacobian.Paper.Pert.ChamberCombinatorics
