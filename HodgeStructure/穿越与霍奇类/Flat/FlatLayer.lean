import FlatThreshold

open PowerSeries Finset SpectralMenu StructureCompetition SupportChoice
open scoped Classical PowerSeries.WithPiTopology
noncomputable section
namespace FlatMotion

variable {M N k j e : ℕ}

theorem occurrences (i : Fin N) (k : ℕ) :
    (muls (layer N (k+1)) i).card = (N-1).choose k := by
  let U := (univ : Finset (Fin N)).erase i
  have hU : U.card = N-1 := by
    simp [U,card_erase_of_mem]
  rw [← hU, ← card_powersetCard]
  apply card_bij (fun j _ => (layer N (k+1) j).erase i)
  · intro j hj
    have hi : i ∈ layer N (k+1) j := (mem_filter.mp hj).2
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
    · rw [card_erase_of_mem hi,size]
      omega
  · intro j hj l hl h
    have hj' : i ∈ layer N (k+1) j := (mem_filter.mp hj).2
    have hl' : i ∈ layer N (k+1) l := (mem_filter.mp hl).2
    apply incomparable
    apply Eq.subset
    calc
      _ = insert i ((layer N (k+1) j).erase i) := (insert_erase hj').symm
      _ = _ := by rw [h,insert_erase hl']
  · intro T hT
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
    have hni : i ∉ T := fun hi => (notMem_erase _ _) (hs hi)
    have hh : insert i T ∈ powersetCard (k+1) (univ : Finset (Fin N)) :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem hni,hc]⟩
    obtain ⟨j,hj⟩ := (label N (k+1)).surjective ⟨insert i T,hh⟩
    have hj' : layer N (k+1) j = insert i T := by unfold layer; rw [hj]
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj']; simp⟩,by rw [hj',erase_insert hni]⟩

def checkAt (N k b q : ℕ) (p : Run e) (v : Fin (N.choose k)) : Prop :=
  ∀ i ∈ layer N k v, ∀ m < q, coeff m (test (layer N k) b p.val i) = 0

/-- Read all coefficients strictly below q, with no internal contact data. -/
theorem transition (hk : k + 1 ≤ N) (he : 0 < e) (hj : 0 < j) (b a : ℕ) :
    Intrinsic (checkAt (e := e) N (k+1) b ((b+1)*((N-1).choose k * e) + a)) j
      (if a = 0 ∨ N.choose (k+1) ≤ j then 0 else 1) := by
  have hv : checkAt (e := e) N (k+1) b ((b+1)*((N-1).choose k * e) + a) =
      hit (e := e) (layer N (k+1)) b (layer N (k+1)) a := by
    funext p v
    simp only [checkAt, hit, passes, occurrences, nat_le_order_iff]
  rw [hv]
  exact jump b hk he hj a

theorem six (he : 0 < e) (hj : 0 < j) (b a : ℕ) :
    Intrinsic (checkAt (e := e) 6 3 b ((b+1)*(10*e) + a)) j
      (if a = 0 ∨ 20 ≤ j then 0 else 1) := by
  exact transition (N := 6) (k := 2) (by decide) he hj b a

end FlatMotion
end