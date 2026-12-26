import ActualBadCells
import LowGateMain
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

theorem rawMap_zero_eq : rawMap 0 = (id : Coeff (2^0)→Coeff (2^0)) := by
  funext z i
  fin_cases i <;> simp [rawMap,rawPoly,readout,line,wire,weights,row,slots,width,Finset.sum_range_succ,coeff_mul]
  all_goals norm_num [id,Finset.Nat.antidiagonal_succ,coeff_X]

theorem general_zero_actual {S:Set (RawWeights 0)}
    (hS:S=robustLocus (rawMap 0) ∨ S=maximalLocus (rawMap 0) ∨ S=openLocus (rawMap 0))
    {x:RawWeights 0} :
    connectedComponentIn S x=univ ∧
      (∀ δ:Gap,sInf ((fun θ=>profile δ (rawMap 0 θ)) '' connectedComponentIn S x)=E 0 δ.val) ∧
      (∀ y∈outputClosure (rawMap 0),∀ η>0,∃ θ∈connectedComponentIn S x,profileDistance (rawMap 0 θ) y<η) := by
  rw [rawMap_zero_eq] at hS ⊢
  obtain ⟨hC,hinf,ha⟩ := zero_budget_consumer S hS x
  exact ⟨hC,hinf,fun y _ η hη=>ha y η hη⟩

theorem actual_high_budget_closed_outputs {m:ℕ} (hm:3≤m)
    (hguard:∀ (p:SignPattern m) (z:{z:RawWeights m // z∈fullDegree m}),
      (rawChartHomeo m z).val∈actualGoodAmbient m p →
      unitLocalGood m (centerExtract (rawNormalizationHomeo m z).1))
    {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m false ∨
    closure (rawMap m '' connectedComponentIn S x) = rawSignClosed m true ∨
    closure (rawMap m '' connectedComponentIn S x) = outputClosure (rawMap m) := by
  let G := fun p:SignPattern m=>liftChartSet m (actualGoodAmbient m p)
  have hsub : ∀ p,G p⊆patternSheet m p := by
    intro p
    rw [patternSheet_lift]
    exact liftChartSet_mono sdiff_subset
  have hdom : ∀ p,actualGoodAmbient m p⊆chartDomain m :=
    fun p=>sdiff_subset.trans (ambientSheet_subset_domain m p.1 _ _)
  have hd : ∀ p,patternSheet m p⊆closure (G p) := by
    intro p
    rw [patternSheet_lift]
    exact liftChartSet_dense (hdom p) (actualGoodAmbient_dense_path (by omega) p).1
  have hc : ∀ p,IsPathConnected (G p) := fun p =>
    liftChartSet_path (actualGoodAmbient_dense_path (by omega) p).2 (hdom p)
  apply actual_good_cells_closed_outputs G hsub hd hc _ hx
  intro p
  have h : G p⊆robustLocus (rawMap m) := actualGoodAmbient_robust hm hguard p
  rcases hS with rfl|rfl|rfl
  · exact h
  · exact h.trans (robust_subset_maximal _)
  · exact h.trans (robust_subset_open _)

/-- All original budgets with exact raw coefficient input, only the final
actual geometric guard is still a separate premise in this wrapper. -/
theorem general_all_budget_with_guard
    (hguard:∀ m,3≤m → ∀ (p:SignPattern m) (z:{z:RawWeights m // z∈fullDegree m}),
      (rawChartHomeo m z).val∈actualGoodAmbient m p →
      unitLocalGood m (centerExtract (rawNormalizationHomeo m z).1))
    (m:ℕ) {S:Set (RawWeights m)}
    (hS:S=robustLocus (rawMap m) ∨ S=maximalLocus (rawMap m) ∨ S=openLocus (rawMap m))
    {x:RawWeights m} (hx:x∈S) :
    ∃ G:Set (RawWeights m), IsOpen G ∧ IsPathConnected G ∧ G⊆connectedComponentIn S x ∧
      (∀ y∈outputClosure (rawMap m),∀ η>0,∃ θ∈G,profileDistance (rawMap m θ) y<η) ∧
      (∀ δ:Gap,sInf ((fun θ=>profile δ (rawMap m θ)) '' connectedComponentIn S x)=E m δ.val) := by
  by_cases hm0:m=0
  · subst m
    obtain ⟨hC,hinf,ha⟩ := general_zero_actual hS (x:=x)
    exact ⟨univ,isOpen_univ,isPathConnected_univ,by rw [hC],
      fun y hy η hη=>by obtain ⟨θ,_,hh⟩:=ha y hy η hη; exact ⟨θ,mem_univ _,hh⟩,hinf⟩
  · by_cases hlow:m=1∨m=2
    · obtain ⟨p,h⟩ := LowGate.general_low_budget hlow hS hx
      exact ⟨patternSheet m p,h⟩
    · obtain ⟨p,h⟩ := actual_high_budget_consumer (by omega) (hguard m (by omega)) hS hx
      exact ⟨liftChartSet m (actualGoodAmbient m p),h⟩

end
end MF01.General
