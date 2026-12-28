import BandOrder
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Finset Filter Topology Set
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
attribute [local irreducible] orderedHeight
variable {C : Type*} [TopologicalSpace C]

theorem each_height_sorted (f : Fin 35 → C → ℝ) (x : C) (i : Fin 35) :
    ∃ k : Fin 35,orderedHeight f k x=f i x := by
  have sub : lowerLabels f x (f i x) ⊆ weakLowerLabels f x (f i x) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,le_of_lt (mem_filter.mp hj).2⟩
  have neq : lowerLabels f x (f i x) ≠ weakLowerLabels f x (f i x) := by
    intro h
    have hi : i∈weakLowerLabels f x (f i x) := by simp [weakLowerLabels]
    rw [←h] at hi
    exact lt_irrefl _ (mem_filter.mp hi).2
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩)
  have hc : (weakLowerLabels f x (f i x)).card≤35 := by
    simpa only [Fintype.card_fin] using card_le_univ (weakLowerLabels f x (f i x))
  let k : Fin 35 := ⟨(lowerLabels f x (f i x)).card,by omega⟩
  exact ⟨k,(label_count_at_tie f x (f i x) k).mpr ⟨le_rfl,hlt⟩⟩

def firstIndex : Fin 35 := ⟨0,by decide⟩
def lastIndex : Fin 35 := ⟨34,by decide⟩
def lowerIndex (j : Fin 34) : Fin 35 := ⟨j.val,by omega⟩
def upperIndex (j : Fin 34) : Fin 35 := ⟨j.val+1,by omega⟩
abbrev BandIndex := Bool ⊕ Fin 34

def bandSet (f : Fin 35 → C → ℝ) : BandIndex → Set (C×ℝ)
  | Sum.inl false => {p | p.2 < orderedHeight f firstIndex p.1}
  | Sum.inl true => {p | orderedHeight f lastIndex p.1 < p.2}
  | Sum.inr j => {p | orderedHeight f (lowerIndex j) p.1 < p.2 ∧ p.2 < orderedHeight f (upperIndex j) p.1}

def complement (f : Fin 35 → C → ℝ) : Set (C×ℝ) := {p | ∀ i, p.2≠f i p.1}

theorem band_open (f : Fin 35 → C → ℝ) (hf : ∀ i,Continuous (f i)) (k : BandIndex) :
    IsOpen (bandSet f k) := by
  have hc (i:Fin 35) : Continuous (fun p : C×ℝ => orderedHeight f i p.1) :=
    (orderedHeight_continuous f hf i).comp continuous_fst
  rcases k with (_|_)|j
  · exact isOpen_lt continuous_snd (hc _)
  · exact isOpen_lt (hc _) continuous_snd
  · exact (isOpen_lt (hc _) continuous_snd).inter (isOpen_lt continuous_snd (hc _))

theorem band_avoids (f : Fin 35 → C → ℝ) (k : BandIndex) :
    bandSet f k ⊆ complement f := by
  intro p hp i e
  obtain ⟨j,hj⟩ := each_height_sorted f p.1 i
  have he : orderedHeight f j p.1=p.2 := hj.trans e.symm
  rcases k with (_|_)|l
  · have hh := orderedHeight_mono f p.1 (show firstIndex≤j by change 0≤j.val;omega)
    simp only [bandSet,Set.mem_ofPred_eq] at hp
    dsimp only at hh
    rw [he] at hh
    exact (not_lt_of_ge hh) hp
  · have hj' : j≤lastIndex := by change j.val≤34;omega
    have hh := orderedHeight_mono f p.1 hj'
    simp only [bandSet,Set.mem_ofPred_eq] at hp
    dsimp only at hh
    rw [he] at hh
    exact (not_lt_of_ge hh) hp
  · simp only [bandSet,Set.mem_ofPred_eq] at hp
    by_cases h : j≤lowerIndex l
    · have hh := orderedHeight_mono f p.1 h
      dsimp only at hh
      rw [he] at hh
      exact (not_lt_of_ge hh) hp.1
    · have h' : upperIndex l≤j := by
        change l.val+1≤j.val
        change ¬ j.val≤l.val at h
        omega
      have hh := orderedHeight_mono f p.1 h'
      dsimp only at hh
      rw [he] at hh
      exact (not_lt_of_ge hh) hp.2

theorem band_rank (f : Fin 35 → C → ℝ) (k : BandIndex) (p : C×ℝ) (hp : p∈bandSet f k) :
    (lowerLabels f p.1 p.2).card = match k with
      | Sum.inl false => 0
      | Sum.inl true => 35
      | Sum.inr j => j.val+1 := by
  have he : lowerLabels f p.1 p.2=weakLowerLabels f p.1 p.2 := by
    ext i
    simp only [lowerLabels,weakLowerLabels,mem_filter,Finset.mem_univ,true_and]
    exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h (Ne.symm (band_avoids f k hp i))⟩
  rcases k with (_|_)|j
  · simp only [bandSet,Set.mem_ofPred_eq] at hp
    have h : ¬(orderedHeight f firstIndex p.1 < p.2) := not_lt_of_ge hp.le
    rw [orderedHeight_lt_iff] at h
    change ¬ 1≤(lowerLabels f p.1 p.2).card at h
    change (lowerLabels f p.1 p.2).card=0
    omega
  · simp only [bandSet,Set.mem_ofPred_eq] at hp
    rw [orderedHeight_lt_iff] at hp
    have hc : (lowerLabels f p.1 p.2).card≤35 := by simpa using card_le_univ (lowerLabels f p.1 p.2)
    change 35≤(lowerLabels f p.1 p.2).card at hp
    change (lowerLabels f p.1 p.2).card=35
    omega
  · simp only [bandSet,Set.mem_ofPred_eq] at hp
    have hh := (orderedHeight_lt_iff f (lowerIndex j) p.1 p.2).mp hp.1
    have hn : ¬ (orderedHeight f (upperIndex j) p.1≤p.2) := not_le.mpr hp.2
    rw [orderedHeight_le_iff,←he] at hn
    change j.val+1≤(lowerLabels f p.1 p.2).card at hh
    change ¬ j.val+1+1≤(lowerLabels f p.1 p.2).card at hn
    change (lowerLabels f p.1 p.2).card=j.val+1
    omega

theorem band_disjoint (f : Fin 35 → C → ℝ) :
    Pairwise (Function.onFun Disjoint (bandSet f)) := by
  intro a b h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have e := (band_rank f a p hp).symm.trans (band_rank f b p hq)
  rcases a with (_|_)|a <;> rcases b with (_|_)|b <;> simp only at e
  all_goals first | exact h rfl | omega | exact h (congrArg Sum.inr (Fin.ext (by omega)))

theorem band_covers (f : Fin 35 → C → ℝ) :
    ⋃ k, bandSet f k = complement f := by
  ext p
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact band_avoids f k hk
  · intro hp
    have he (k : Fin 35) : orderedHeight f k p.1 ≠ p.2 := by
      obtain ⟨i,hi⟩ := orderedHeight_attained f k p.1
      exact fun e => hp i (e.symm.trans hi)
    let r := (lowerLabels f p.1 p.2).card
    have hr : r≤35 := by simpa [r] using card_le_univ (lowerLabels f p.1 p.2)
    by_cases h0 : r=0
    · apply mem_iUnion.mpr
      refine ⟨Sum.inl false,?_⟩
      simp only [bandSet,Set.mem_ofPred_eq]
      have hn : ¬ orderedHeight f firstIndex p.1 < p.2 := by
        rw [orderedHeight_lt_iff];change ¬ 0+1≤r;omega
      exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (he firstIndex))
    · by_cases h35 : r=35
      · apply mem_iUnion.mpr
        refine ⟨Sum.inl true,?_⟩
        simp only [bandSet,Set.mem_ofPred_eq]
        rw [orderedHeight_lt_iff];change 34+1≤r;omega
      · let j : Fin 34 := ⟨r-1,by omega⟩
        refine mem_iUnion.mpr ⟨Sum.inr j,?_⟩
        simp only [bandSet,Set.mem_ofPred_eq]
        constructor
        · rw [orderedHeight_lt_iff]
          change r-1+1≤r;omega
        · have hn : ¬ orderedHeight f (upperIndex j) p.1<p.2 := by
            rw [orderedHeight_lt_iff]
            change ¬ r-1+1+1≤r;omega
          exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (he _))

#print axioms band_open
#print axioms band_rank
#print axioms band_disjoint
#print axioms band_covers
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
