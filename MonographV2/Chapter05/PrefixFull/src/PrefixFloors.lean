import PrefixEightBound
import PrefixDimension
import PrefixCheckSix
import PrefixCheckEight
import PrefixCheckNine
import PrefixScreens.M10L88H5.Part005
import PrefixPowers.M10L85H3.Part003

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds
open MultiplicationBudget.AlgebraicBoundary
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
open Screen
noncomputable section

variable {m L h r : ℕ}

theorem Exclusion.no_open (E : Exclusion m L h) {A : Set CutMat}
    (hA : Semi (fun P => P∈A)) (hDim : dimension A≤h)
    (hL : L≤r) : interior (familyOutputs A m r)=∅ := by
  by_contra hn
  obtain ⟨c,hc⟩ := family_cut_field hA hDim
  let _ : Countable (generated c) := generated_countable c
  have hdense := independent_dense_over (generated c) (N:=r+1)
  obtain ⟨y,hy,hi⟩ := (dense_iff_inter_open.mp hdense) _ isOpen_interior
    (Set.ne_empty_iff_nonempty.mp hn)
  obtain ⟨n,hn,b,V,p,H,hp,hdegree,rfl⟩ := interior_subset hy
  change AlgebraicIndependent (generated c) (fun i:Fin (r+1) => p.coeff i.val) at hi
  have hiQ : AlgebraicIndependent ℚ (fun i:Fin (r+1) => p.coeff i.val) :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ (generated c)).injective hi
  obtain ⟨k,hkn,hist,hpre⟩ := H.compress hc
  have hupper : r≤k^2+1 := (history_budget hist).upper hp hiQ
  have big := E.full.trans_le hL
  have hk:k=m := by
    by_contra he
    have hs := Nat.pow_le_pow_left (show k≤m-1 by omega) 2
    omega
  have hn0:n=m := by omega
  have hpre' := hpre (by omega:k=n)
  rw [hn0] at hpre'
  exact checked_excludes E.check E.budget E.floor hL big E.wide hpre' hp hdegree hi

/-- The conclusion applies to every larger exact degree. -/
def RequiredDimension (m L h : ℕ) : Prop :=
  ∀ r≥L, ∀ A:Set CutMat, Semi (fun P => P∈A) →
    (interior (familyOutputs A m r)).Nonempty → h ≤ dimension A

theorem Exclusion.required (E : Exclusion m L h) : RequiredDimension m L (h+1) := by
  intro r hr A hA hopen
  by_contra! hbad
  exact (Set.ne_empty_iff_nonempty.mpr hopen) (E.no_open hA (by omega) hr)

theorem lower_at_real_floors :
    RequiredDimension 6 30 6 ∧ RequiredDimension 7 42 5 ∧ RequiredDimension 8 55 5 ∧
    RequiredDimension 9 70 5 ∧ RequiredDimension 10 85 4 := by
  exact ⟨Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test sixThirty⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test sevenFortyTwo⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test eightFiftyFive⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test nineSeventy⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,tight_test M10L85H3.checked⟩⟩

theorem lower_at_algebraic_floors :
    RequiredDimension 6 32 9 ∧ RequiredDimension 7 44 9 ∧ RequiredDimension 8 56 5 ∧
    RequiredDimension 9 72 6 ∧ RequiredDimension 10 88 6 ∧ RequiredDimension 11 108 6 := by
  exact ⟨Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test sixThirtyTwo⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test sevenFortyFour⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test eightFiftySix⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test nineSeventyTwo⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,basic_test M10L88H5.checked⟩,
    Exclusion.required ⟨by decide,by decide,by decide,by decide,tight_test elevenOneHundredEight⟩⟩

#print axioms lower_at_real_floors
#print axioms lower_at_algebraic_floors
end
end MF25.PrefixFreedom
