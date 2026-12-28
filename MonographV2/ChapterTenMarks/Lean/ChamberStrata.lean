import ChamberSphereActual
namespace Chapter10.WeakJacobian.Paper.Pert
open Finset ChamberCombinatorics
open scoped BigOperators
noncomputable section
set_option linter.unnecessarySeqFocus false
open Classical
variable {W : Type*} [DecidableEq W]
def actualTriples (p : Finset (Fin 7) → W) :=
  (spaces p).biUnion (fun w => (labels p w).powersetCard 3)
theorem mem_actualTriples (p : Finset (Fin 7) → W) (t : Finset (Fin 7)) :
    t∈actualTriples p ↔ activeTriple p t :=by
  unfold actualTriples activeTriple
  simp only [mem_biUnion,mem_powersetCard]
  constructor
  · intro ha
    obtain ⟨w,hw,ht⟩:=ha
    exact ⟨ht.2,w,hw,ht.1⟩
  · rintro ⟨ht,w,hw,sub⟩
    exact ⟨w,hw,sub,ht⟩
theorem triple_count_identity (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hs : ∀ w ∈ spaces p, (labels p w).card=2 ∨ (labels p w).card=3 ∨
       (labels p w).card=4 ∨ (labels p w).card=7) :
    (actualTriples p).card =
      ((spaces p).filter (fun w => (labels p w).card=3)).card +
      4*((spaces p).filter (fun w => (labels p w).card=4)).card +
      35*((spaces p).filter (fun w => (labels p w).card=7)).card :=by
  have hd : (↑(spaces p) : Set W).PairwiseDisjoint (fun w => (labels p w).powersetCard 3) :=by
    intro v hv w hw ne
    apply disjoint_left.mpr
    intro t htv htw
    have s := card_le_card (subset_inter (mem_powersetCard.mp htv).1 (mem_powersetCard.mp htw).1)
    have b := different_space_labels p h v w hv hw ne
    have c := (mem_powersetCard.mp htv).2
    omega
  rw [actualTriples,card_biUnion hd]
  have sums (k c : ℕ) :
      (∑ w∈spaces p, if (labels p w).card=k then c else 0) =
        c*((spaces p).filter (fun w => (labels p w).card=k)).card := by
    rw [card_filter,mul_sum]
    apply sum_congr rfl
    intro w hw
    split <;> simp_all
  calc
    _ = ∑ w∈spaces p, ((if (labels p w).card=3 then 1 else 0)+
        (if (labels p w).card=4 then 4 else 0)+(if (labels p w).card=7 then 35 else 0)) :=by
        apply sum_congr rfl
        intro w hw
        rw [card_powersetCard]
        rcases hs w hw with e|e|e|e <;> norm_num [e]; decide +kernel
    _ = _ :=by rw [sum_add_distrib,sum_add_distrib,sums 3 1,sums 4 4,sums 7 35,one_mul]
theorem wall_space_profile (p : Finset (Fin 7) → W)
    (h : ∀ w ∈ spaces p, ∀ q ∈ pairLabels, q ⊆ labels p w → p q=w)
    (hs : ∀ w ∈ spaces p, (labels p w).card=2 ∨ (labels p w).card=3 ∨
       (labels p w).card=4 ∨ (labels p w).card=7)
    (hw : ∀ a b c,activeTriple p a → activeTriple p b → activeTriple p c →
       a≠b → a≠c → b≠c → (a∪b∪c).card≤4) :
    let n := (actualTriples p).card
    (n=0 → (spaces p).card=21) ∧ (n=1 → (spaces p).card=19) ∧
    (n=2 → (spaces p).card=17) ∧ (n=4 → (spaces p).card=16) :=by
  dsimp only
  have ht := triple_count_identity p h hs
  have he := count_identity p h hs
  rcases ht_of_wall_constraint p h hw with ⟨hq,htwo⟩|⟨hq,htwo⟩ <;>
    refine ⟨fun hc=>?_,fun hc=>?_,fun hc=>?_,fun hc=>?_⟩ <;> omega
#print axioms wall_space_profile
end
end Chapter10.WeakJacobian.Paper.Pert
