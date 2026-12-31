import SymCostCorner

namespace SymCost
open Finset

variable {n h k : ℕ} {P A : Point n}

def stratum (h : ℕ) (A : Point n) (k : ℕ) :=
   (cloud n h).filter (fun P => #(P ∩ A) = k)

theorem split_union {S T A : Point n} (hS : S ⊆ A) (hT : T ⊆ Aᶜ) :
    (S ∪ T) ∩ A=S ∧ (S ∪ T) \ A=T ∧ #(S ∪ T)=#S+#T := by
  have hd : Disjoint S T :=
    disjoint_left.mpr fun _ hi hj => mem_compl.mp (hT hj) (hS hi)
  refine ⟨?_,?_,card_union_of_disjoint hd⟩
  · ext i
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hi => mem_compl.mp (hT hi) h.2),
      fun hi => ⟨Or.inl hi,hS hi⟩⟩
  · ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hi => h.2 (hS hi)),
      fun hi => ⟨Or.inr hi,mem_compl.mp (hT hi)⟩⟩

theorem stratum_card (A : Point n) (hk : k ≤ h) :
    #(stratum h A k) = (#A).choose k * (n-#A).choose (h-k) := by
  have he : #(stratum h A k) =
      #((A.powersetCard k) ×ˢ (Aᶜ.powersetCard (h-k))) := by
    refine card_bij' (fun P _ => (P ∩ A,P \ A)) (fun Q _ => Q.1 ∪ Q.2) ?_ ?_ ?_ ?_
    · intro P hp
      obtain ⟨hP,he⟩ := mem_filter.mp hp
      have hs := card_inter_add_card_sdiff P A
      rw [cloud_iff] at hP
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
        mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,by change #(P \ A)=h-k;omega⟩⟩
    · rintro ⟨S,T⟩ h
      obtain ⟨hS,hT⟩ := mem_product.mp h
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hS
      obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hT
      obtain ⟨e,_,hc⟩ := split_union h₁ h₃
      refine mem_filter.mpr ⟨cloud_iff.mpr ?_,?_⟩
      · rw [hc,h₂,h₄,Nat.add_sub_of_le hk]
      · rw [e,h₂]
    · intro P _
      exact (union_comm _ _).trans (sdiff_union_inter P A)
    · rintro ⟨S,T⟩ h
      obtain ⟨hS,hT⟩ := mem_product.mp h
      obtain ⟨he,hd,_⟩ := split_union (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hT).1
      exact Prod.ext he hd
  simpa [card_compl] using he

def room (h a : ℕ) : ℕ :=
   ∑ k ∈ range (h+1), a.choose k * (2*h-a).choose (h-k) * (2*(2*k-a))

def benefit (A P : Point n) := 2*(2*#(P ∩ A)-#A)

theorem hypergeometric (A : Point n) (hn : n=2*h) :
    ∑ P ∈ cloud n h, benefit A P = room h #A := by
  have hmaps (P : Point n) (hp : P ∈ cloud n h) : #(P ∩ A) ∈ range (h+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (cloud_iff.mp hp).le))
  rw [← sum_fiberwise_of_maps_to (g:=fun P => #(P ∩ A)) hmaps]
  apply sum_congr rfl
  intro k hk
  have he : ∀ P ∈ stratum h A k, benefit A P = 2*(2*k-#A) :=
    fun P hp => by rw [benefit,(mem_filter.mp hp).2]
  change (∑ P ∈ stratum h A k, benefit A P) = _
  rw [sum_eq_card_nsmul he,stratum_card _ (Nat.le_of_lt_succ (mem_range.mp hk)),smul_eq_mul,
    show n-#A=2*h-#A by omega]

end SymCost
