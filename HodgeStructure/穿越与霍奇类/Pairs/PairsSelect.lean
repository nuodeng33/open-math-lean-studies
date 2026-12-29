import PairsCount

noncomputable section
namespace RootBudget
variable {K : Type} [Field K] {s : Polynomial K} {n m k r : ℕ}
variable {ι : Type} [Fintype ι]
open Polynomial Finset

variable {B : Type} {S : B → Word ι → Prop}

variable [NeZero (2:K)]

theorem coverEven (hs : IsRootJet (2*m) s) (hm : 0 < m)
    (hu : upperData (2*m) s m k S) : ∃ b, ∀ v, S b v := by
  obtain ⟨q,hq⟩ := fitBoth hs (by omega) (m:=m) le_rfl
  let p : Scheme K ι m k := ⟨fun _ => m,fun _ => q,by simp⟩
  obtain ⟨b,hb⟩ := hu p
  exact ⟨b,fun v => hb v (fun i => hq (v i))⟩

theorem oneFace [DecidableEq ι] (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hu : upperData (2*m+1) s m k S) (F : Finset ι) (hf : F.card = k)
    (w : Word ↥(univ \ F)) :
    ∃ b, ∀ v : Word ι, (∀ i : ↥(univ \ F), v i = w i) → S b v := by
  classical
  obtain ⟨q,hq⟩ := fitBoth hs (by omega) (m:=m+1) (by omega)
  choose p hp using fitOne hs (by omega) (m:=m) le_rfl
  let fees := fun i => m + (if i ∈ F then 1 else 0)
  have hc : ∑ i, fees i ≤ Fintype.card ι * m + k := by
    simp [fees,sum_add_distrib,hf]
  let parts : ι → ℕ → K[X] := fun i =>
    if hi : i ∈ F then q else p (w ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)
  obtain ⟨b,hb⟩ := hu ⟨fees,parts,hc⟩
  refine ⟨b,fun v hv => hb _ (fun i => ?_)⟩
  change Fit _ _ (fees i) (parts i) _
  by_cases hi : i ∈ F
  · simpa [fees,parts,hi] using hq (v i)
  · specialize hv ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
    simpa [fees,parts,hi,←hv] using hp (v i)

theorem coverUpper (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hu : upperData (2*m+1) s m k S) (hk : k ≤ Fintype.card ι) :
    ∃ T : Finset B, T.card ≤ 2^(Fintype.card ι-k) ∧ Covers S T := by
  classical
  obtain ⟨F,hsub,hf⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (by simpa using hk : k ≤ (#(univ : Finset ι)))
  choose b hb using oneFace hs hm hu F hf
  refine ⟨univ.image b,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ,wordsCount,Fintype.card_coe,card_sdiff_of_subset hsub,card_univ,hf]
  · intro v
    let w : Word ↥(univ \ F) := fun i => v i
    exact ⟨b w,mem_image_of_mem _ (mem_univ w),hb w v fun i => rfl⟩


end RootBudget
