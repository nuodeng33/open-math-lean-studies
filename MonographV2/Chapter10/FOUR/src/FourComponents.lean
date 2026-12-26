import FourChartNecessary
open Set
namespace MF01.FourBoundary
noncomputable section
abbrev Signs := Fin 10 → Bool
abbrev ChSpace := (Fin 10 → ℝ) × (Fin 40 → ℝ) × ((ℝ×ℝ)×(ℝ×ℝ))

def chamberSign (b : Signs) : Set (Fin 10 → ℝ) :=
  {x | ∀ i, if b i then 0 < x i else x i < 0}
def anchorSign (b : Signs) : Fin 10 → ℝ := fun i => if b i then 1 else -1
def chamber (b : Signs) : Set ChSpace := chamberSign b ×ˢ (univ ×ˢ corePairs)
def coreOpen : Set ChSpace :=
  {x | (∀ i, x.1 i≠0) ∧ x.2.2∈corePairs}

theorem anchor_sign_mem (b : Signs) : anchorSign b ∈ chamberSign b := by
  intro i
  unfold anchorSign
  cases b i <;> simp

theorem sign_convex (b : Signs) : Convex ℝ (chamberSign b) := by
  intro x hx y hy a c ha hc hac i
  have hx' := hx i
  have hy' := hy i
  change (if b i then 0<a*x i+c*y i else a*x i+c*y i<0)
  rcases hb : b i <;> simp [hb] at hx' hy' ⊢
  · rcases ha.eq_or_lt with ha'|ha'
    · rw [← ha'] at hac
      have cc : c=1 := by linarith
      rw [← ha',cc]; simpa using hy'
    · nlinarith [mul_neg_of_pos_of_neg ha' hx',mul_nonpos_of_nonneg_of_nonpos hc hy'.le]
  · rcases ha.eq_or_lt with ha'|ha'
    · rw [← ha'] at hac
      have cc : c=1 := by linarith
      rw [← ha',cc]; simpa using hy'
    · nlinarith [mul_pos ha' hx',mul_nonneg hc hy'.le]

theorem chamber_pathConnected (b : Signs) : IsPathConnected (chamber b) :=
  ((sign_convex b).isPathConnected ⟨_,anchor_sign_mem b⟩).prod
    (isPathConnected_univ.prod corePairs_pathConnected)

theorem chamber_subset_core (b : Signs) : chamber b ⊆ coreOpen := by
  rintro x ⟨hx,_,hpc⟩
  refine ⟨fun i => ?_,hpc⟩
  have h := hx i
  cases hb : b i <;> simp [hb] at h
  · exact h.ne
  · exact h.ne'

def signsOf (x : ChSpace) : Signs := fun i => decide (0<x.1 i)

theorem mem_chamber_of_core {x : ChSpace} (hx : x∈coreOpen) : x∈chamber (signsOf x) := by
  refine ⟨fun i => ?_,mem_univ _,hx.2⟩
  unfold signsOf
  by_cases h : 0<x.1 i
  · simp [h]
  · have hn : x.1 i<0 := lt_of_le_of_ne (le_of_not_gt h) (hx.1 i)
    simp [h,hn]

theorem sign_fiber_connectedComponent (b : Signs) {x : ChSpace} (hx : x∈chamber b) :
    connectedComponentIn coreOpen x = chamber b := by
  apply subset_antisymm _ ((chamber_pathConnected b).isConnected.isPreconnected.subset_connectedComponentIn hx (chamber_subset_core b))
  intro z hz
  have hzcore := connectedComponentIn_subset _ _ hz
  refine ⟨fun i => ?_,mem_univ _,hzcore.2⟩
  have hpre : IsPreconnected (connectedComponentIn coreOpen x) := isPreconnected_connectedComponentIn
  have hcont : ContinuousOn (fun q : ChSpace => q.1 i) (connectedComponentIn coreOpen x) :=
    (by fun_prop : Continuous fun q : ChSpace => q.1 i).continuousOn
  have hne : ∀ y ∈ connectedComponentIn coreOpen x, y.1 i≠0 :=
    fun y hy => (connectedComponentIn_subset _ _ hy).1 i
  have hxm : x∈connectedComponentIn coreOpen x := mem_connectedComponentIn (chamber_subset_core b hx)
  have hs := hx.1 i
  cases hb : b i <;> simp [hb] at hs ⊢
  · exact hpre.gt_of_ne hcont hne ⟨x,hxm,hs⟩ hz
  · exact hpre.lt_of_ne hcont hne ⟨x,hxm,hs⟩ hz

theorem sign_fiber_pathComponent (b : Signs) {x : ChSpace} (hx : x∈chamber b) :
    pathComponentIn coreOpen x = chamber b := by
  apply subset_antisymm _ ((chamber_pathConnected b).subset_pathComponentIn hx (chamber_subset_core b))
  rw [← sign_fiber_connectedComponent b hx]
  exact (isPathConnected_pathComponentIn (chamber_subset_core b hx)).isConnected.isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self (chamber_subset_core b hx)) (fun _ hy => hy.target_mem)

theorem chambers_injective : Function.Injective chamber := by
  intro b c h
  funext i
  have hx : (anchorSign b,0,((1,1),(1,1)))∈chamber b := ⟨anchor_sign_mem b,mem_univ _,by norm_num [corePairs]⟩
  rw [h] at hx
  have hh := hx.1 i
  unfold anchorSign at hh
  cases hb : b i <;> cases hc : c i <;> simp_all <;> norm_num at hh

def componentSet : Set (Set ChSpace) := {S | ∃ x∈coreOpen, S = pathComponentIn coreOpen x}

theorem components_range : componentSet = range chamber := by
  ext S
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨signsOf x,(sign_fiber_pathComponent _ (mem_chamber_of_core hx)).symm⟩
  · rintro ⟨b,rfl⟩
    let x : ChSpace := (anchorSign b,0,((1,1),(1,1)))
    have hx : x∈chamber b := ⟨anchor_sign_mem b,mem_univ _,by norm_num [corePairs,x]⟩
    exact ⟨x,chamber_subset_core b hx,(sign_fiber_pathComponent _ hx).symm⟩

theorem chart_component_count : Nat.card componentSet = 1024 := by
  rw [components_range,Nat.card_congr (Equiv.ofInjective chamber chambers_injective).symm]
  rw [Nat.card_fun]
  norm_num

#print axioms sign_fiber_connectedComponent
#print axioms sign_fiber_pathComponent
#print axioms chart_component_count
end
end MF01.FourBoundary
