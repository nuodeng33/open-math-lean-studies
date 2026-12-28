import ChamberGiven
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Finset
open StructureCompetition.PencilSelection StructureCompetition.SevenMarks
open ChamberCombinatorics
noncomputable section
open Classical
def pairAssignment (g : PairIndex → Target → Raw45) (y : Target) (q : Finset (Fin 7)) : Raw45 :=
  if h : q∈pairLabels then g ⟨q,h⟩ y else baseR
theorem assignment_on (g : PairIndex → Target → Raw45) (y : Target) (q : PairIndex) :
    pairAssignment g y q.val = g q y := by simp [pairAssignment,q.property]
theorem assigned_labels (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
    (U : Set Raw45) (y : Target)
    (hg : ∀ p : PairIndex, g p y∈U ∧ targetOf (g p y)=y ∧
      ∀ i∈p.val,movingNormal (u i) (g p y)=0)
    (uniq : ∀ p : PairIndex,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y)
    (w : Raw45) (hw : w∈spaces (pairAssignment g y)) :
    w∈U ∧ targetOf w=y ∧
    labels (pairAssignment g y) w = univ.filter (fun i => movingNormal (u i) w=0) := by
  let p := pairAssignment g y
  obtain ⟨q,hq,hwq⟩ := mem_image.mp hw
  have hgw := hg ⟨q,hq⟩
  have he : g ⟨q,hq⟩ y = w := by rw [←assignment_on g y ⟨q,hq⟩]; exact hwq
  rw [he] at hgw
  refine ⟨hgw.1,hgw.2.1,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨r,hr,hri⟩ := mem_biUnion.mp hi
    have hr' := mem_filter.mp hr
    have h := (hg ⟨r,hr'.1⟩).2.2 i hri
    have he' : g ⟨r,hr'.1⟩ y = w := by rw [←assignment_on g y ⟨r,hr'.1⟩]; exact hr'.2
    exact mem_filter.mpr ⟨mem_univ _,he' ▸ h⟩
  · intro hi
    have hzero := (mem_filter.mp hi).2
    obtain ⟨a,b,ne,hqab⟩ := card_eq_two.mp (mem_powersetCard.mp hq).2
    have hne : ∃ j∈q, i≠j := by
      by_cases h : i=a
      · exact ⟨b,by simp [hqab],by simpa [h] using ne⟩
      · exact ⟨a,by simp [hqab],h⟩
    obtain ⟨j,hj,hn⟩ := hne
    let r : Finset (Fin 7) := {i,j}
    have hr : r∈pairLabels := mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j,hn,rfl⟩⟩
    have hz : ∀ k∈r,movingNormal (u k) w=0 := by
      intro k hk
      simp only [r,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact hzero
      · exact hgw.2.2 _ hj
    have eu := uniq ⟨r,hr⟩ w hgw.1 hgw.2.1 hz
    have hassign : p r=w := by
      change pairAssignment g y r=w
      rw [show r=(⟨r,hr⟩ : PairIndex).val from rfl,assignment_on]
      exact eu.symm
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hassign⟩,by simp [r]⟩

theorem actual_clique (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
    (U : Set Raw45) (y : Target)
    (hg : ∀ p : PairIndex, g p y∈U ∧ targetOf (g p y)=y ∧
      ∀ i∈p.val,movingNormal (u i) (g p y)=0)
    (uniq : ∀ p : PairIndex,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y) :
    ∀ w∈spaces (pairAssignment g y), ∀ q∈pairLabels, q ⊆ labels (pairAssignment g y) w →
      pairAssignment g y q=w := by
  intro w hw q hq hsub
  obtain ⟨hu,hy,he⟩ := assigned_labels u g U y hg uniq w hw
  have hn : ∀ i∈q,movingNormal (u i) w=0 := by
    intro i hi
    have h' := hsub hi
    rw [he] at h'
    exact (mem_filter.mp h').2
  rw [show q=(⟨q,hq⟩ : PairIndex).val from rfl,assignment_on]
  exact (uniq ⟨q,hq⟩ w hu hy hn).symm

theorem actual_fiber_sizes (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
    (U : Set Raw45) (y : Target)
    (hg : ∀ p : PairIndex, g p y∈U ∧ targetOf (g p y)=y ∧
      ∀ i∈p.val,movingNormal (u i) (g p y)=0)
    (uniq : ∀ p : PairIndex,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y)
    (hfive : ∀ x∈U,∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i,movingNormal (u (v i)) x=0) →
      ∀ i,movingNormal (u i) x=0) :
    ∀ w∈spaces (pairAssignment g y),
      (labels (pairAssignment g y) w).card=2 ∨ (labels (pairAssignment g y) w).card=3 ∨
      (labels (pairAssignment g y) w).card=4 ∨ (labels (pairAssignment g y) w).card=7 := by
  intro w hw
  obtain ⟨hu,hy,he⟩ := assigned_labels u g U y hg uniq w hw
  let S := labels (pairAssignment g y) w
  have hS : S=univ.filter (fun i => movingNormal (u i) w=0) := he
  obtain ⟨q,hq,hval⟩ := mem_image.mp hw
  have hsub : q⊆S := by
    intro i hi
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,hval⟩,hi⟩
  have hcard : q.card=2 := (mem_powersetCard.mp hq).2
  have hlow := card_le_card hsub
  by_cases hh : 5≤S.card
  · obtain ⟨t,ht,hcard⟩ := exists_subset_card_eq hh
    let v := t.orderEmbOfFin hcard
    have hn : ∀ i, movingNormal (u (v i)) w=0 := by
      intro i
      have h := ht (orderEmbOfFin_mem t hcard i)
      rw [hS] at h
      exact (mem_filter.mp h).2
    have hall := hfive w hu v v.strictMono hn
    have hu' : S=univ := by simp [hS,hall]
    exact Or.inr (Or.inr (Or.inr (by simpa [S] using congrArg card hu')))
  · change S.card=2 ∨ S.card=3 ∨ S.card=4 ∨ S.card=7
    omega

#print axioms assigned_labels
#print axioms actual_clique
#print axioms actual_fiber_sizes
end
end Chapter10.WeakJacobian.Paper.Pert
