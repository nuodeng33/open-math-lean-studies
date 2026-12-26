import Ch4.TaylorA
import Ch4.TaylorB
import Ch4.TaylorC
import Ch4.TaylorInverse

/-! One regular branch for each of the three programs. Each point on
the branch carries all six initial-row certificates at once. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open MatrixCertificates.Dyadic Cubic32 Metric
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section

private lemma center_B_eq (i : Fin 33) :
    chartShape .product20 (cp Boundary31.box) i = Boundary31.fc i := by
  unfold chartShape
  have hlist : chartListShape .product20 (cp Boundary31.box) = chartList (cp Boundary31.box) := rfl
  rw [hlist, Boundary31.centerList, List.getElem?_ofFn]
  simp [i.isLt]

private lemma jac_B_eq (i : Fin 33) :
    (chartShape .product20 (inputJet Boundary31.box) i).slope = Boundary31.ji i := by
  have hch : chartShape .product20 (inputJet Boundary31.box) i =
      Cubic32.chart (inputJet Boundary31.box) i := rfl
  rw [hch]
  funext j
  have hchk : Boundary31.Cell j := by
    fin_cases j
    · exact Boundary31.cell0
    · exact Boundary31.cell1
    · exact Boundary31.cell2
    · exact Boundary31.cell3
    · exact Boundary31.cell4
    · exact Boundary31.cell5
    · exact Boundary31.cell6
    · exact Boundary31.cell7
    · exact Boundary31.cell8
    · exact Boundary31.cell9
    · exact Boundary31.cell10
    · exact Boundary31.cell11
    · exact Boundary31.cell12
    · exact Boundary31.cell13
    · exact Boundary31.cell14
    · exact Boundary31.cell15
    · exact Boundary31.cell16
    · exact Boundary31.cell17
    · exact Boundary31.cell18
    · exact Boundary31.cell19
    · exact Boundary31.cell20
    · exact Boundary31.cell21
    · exact Boundary31.cell22
    · exact Boundary31.cell23
    · exact Boundary31.cell24
    · exact Boundary31.cell25
    · exact Boundary31.cell26
    · exact Boundary31.cell27
    · exact Boundary31.cell28
    · exact Boundary31.cell29
    · exact Boundary31.cell30
    · exact Boundary31.cell31
    · exact Boundary31.cell32
  have h := congrArg (fun l : List I => l[i.val]?.getD 0) hchk.1
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some] at h
  unfold Cubic32.chart
  cases hx : (chartList (inputJet Boundary31.box))[i.val]? <;> simpa [hx] using! h

private lemma bounds33_B_ok :
    (∀ i : Fin 33, rowBound (errI (fun k j => I.point (Boundary31.r k j)) Boundary31.ji i) ≤ Boundary31.lb) ∧
    (∀ i : Fin 33, (dotI (fun j => I.point (Boundary31.r i j))
      (fun j => Boundary31.fc j + -(I.point (Boundary31.target j)))).bound ≤ Boundary31.eb) ∧
    (∀ i : Fin 33, rowBound (fun j => I.point (Boundary31.r i j)) ≤ Boundary31.rb) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact Boundary31.cell0.2.1
    · exact Boundary31.cell1.2.1
    · exact Boundary31.cell2.2.1
    · exact Boundary31.cell3.2.1
    · exact Boundary31.cell4.2.1
    · exact Boundary31.cell5.2.1
    · exact Boundary31.cell6.2.1
    · exact Boundary31.cell7.2.1
    · exact Boundary31.cell8.2.1
    · exact Boundary31.cell9.2.1
    · exact Boundary31.cell10.2.1
    · exact Boundary31.cell11.2.1
    · exact Boundary31.cell12.2.1
    · exact Boundary31.cell13.2.1
    · exact Boundary31.cell14.2.1
    · exact Boundary31.cell15.2.1
    · exact Boundary31.cell16.2.1
    · exact Boundary31.cell17.2.1
    · exact Boundary31.cell18.2.1
    · exact Boundary31.cell19.2.1
    · exact Boundary31.cell20.2.1
    · exact Boundary31.cell21.2.1
    · exact Boundary31.cell22.2.1
    · exact Boundary31.cell23.2.1
    · exact Boundary31.cell24.2.1
    · exact Boundary31.cell25.2.1
    · exact Boundary31.cell26.2.1
    · exact Boundary31.cell27.2.1
    · exact Boundary31.cell28.2.1
    · exact Boundary31.cell29.2.1
    · exact Boundary31.cell30.2.1
    · exact Boundary31.cell31.2.1
    · exact Boundary31.cell32.2.1
  · fin_cases i
    · exact Boundary31.cell0.2.2.1
    · exact Boundary31.cell1.2.2.1
    · exact Boundary31.cell2.2.2.1
    · exact Boundary31.cell3.2.2.1
    · exact Boundary31.cell4.2.2.1
    · exact Boundary31.cell5.2.2.1
    · exact Boundary31.cell6.2.2.1
    · exact Boundary31.cell7.2.2.1
    · exact Boundary31.cell8.2.2.1
    · exact Boundary31.cell9.2.2.1
    · exact Boundary31.cell10.2.2.1
    · exact Boundary31.cell11.2.2.1
    · exact Boundary31.cell12.2.2.1
    · exact Boundary31.cell13.2.2.1
    · exact Boundary31.cell14.2.2.1
    · exact Boundary31.cell15.2.2.1
    · exact Boundary31.cell16.2.2.1
    · exact Boundary31.cell17.2.2.1
    · exact Boundary31.cell18.2.2.1
    · exact Boundary31.cell19.2.2.1
    · exact Boundary31.cell20.2.2.1
    · exact Boundary31.cell21.2.2.1
    · exact Boundary31.cell22.2.2.1
    · exact Boundary31.cell23.2.2.1
    · exact Boundary31.cell24.2.2.1
    · exact Boundary31.cell25.2.2.1
    · exact Boundary31.cell26.2.2.1
    · exact Boundary31.cell27.2.2.1
    · exact Boundary31.cell28.2.2.1
    · exact Boundary31.cell29.2.2.1
    · exact Boundary31.cell30.2.2.1
    · exact Boundary31.cell31.2.2.1
    · exact Boundary31.cell32.2.2.1
  · fin_cases i
    · exact Boundary31.cell0.2.2.2
    · exact Boundary31.cell1.2.2.2
    · exact Boundary31.cell2.2.2.2
    · exact Boundary31.cell3.2.2.2
    · exact Boundary31.cell4.2.2.2
    · exact Boundary31.cell5.2.2.2
    · exact Boundary31.cell6.2.2.2
    · exact Boundary31.cell7.2.2.2
    · exact Boundary31.cell8.2.2.2
    · exact Boundary31.cell9.2.2.2
    · exact Boundary31.cell10.2.2.2
    · exact Boundary31.cell11.2.2.2
    · exact Boundary31.cell12.2.2.2
    · exact Boundary31.cell13.2.2.2
    · exact Boundary31.cell14.2.2.2
    · exact Boundary31.cell15.2.2.2
    · exact Boundary31.cell16.2.2.2
    · exact Boundary31.cell17.2.2.2
    · exact Boundary31.cell18.2.2.2
    · exact Boundary31.cell19.2.2.2
    · exact Boundary31.cell20.2.2.2
    · exact Boundary31.cell21.2.2.2
    · exact Boundary31.cell22.2.2.2
    · exact Boundary31.cell23.2.2.2
    · exact Boundary31.cell24.2.2.2
    · exact Boundary31.cell25.2.2.2
    · exact Boundary31.cell26.2.2.2
    · exact Boundary31.cell27.2.2.2
    · exact Boundary31.cell28.2.2.2
    · exact Boundary31.cell29.2.2.2
    · exact Boundary31.cell30.2.2.2
    · exact Boundary31.cell31.2.2.2
    · exact Boundary31.cell32.2.2.2


def allInitialRows (s : Rank32.Shape) (p : Fin 35 → ℝ) : Prop :=
  ∀ i : Fin 6, Function.Bijective (evaluateLow s p (n:=i.val+2) (by omega)) ∧
    ∃ U, boundedBasis s p (n:=i.val+2) (by omega) U

theorem target_eq (t : Fin 33 → ℤ)
    (h : ∀ i, t i = if i.val = 31 ∨ i.val = 32 then scale else 0) (i : Fin 33) :
    scaled (t i) = center i := by
  rw [h]
  unfold scaled center
  split_ifs <;> simp [I.scale_pos.ne']

theorem three_regular_branches (s : Rank32.Shape) :
    ∃ (d : Box) (δ : ℝ) (G : V 33 → V 33), 0 < δ ∧
      ∀ y ∈ ball center δ, branch s d G y ∧ allInitialRows s (par d (G y)) := by
  cases s with
  | square16 =>
    obtain ⟨G,hG⟩ := branch_of_data .square16 TaylorA.box TaylorA.target
      TaylorA.eta TaylorA.eb TaylorA.rb TaylorA.lb TaylorA.rnum TaylorA.fc TaylorA.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (center_eq_of_list .square16 TaylorA.box TaylorA.fc TaylorA.center_list_eq)
      (fastJet_slope_eq .square16 TaylorA.box TaylorA.ji TaylorA.fastJet_slopes_eq)
      TaylorA.bounds33_ok.1 TaylorA.bounds33_ok.2.1 TaylorA.bounds33_ok.2.2
      (target_eq _ (fun _ => rfl))
    refine ⟨TaylorA.box,scaled TaylorA.eta,G,div_pos (by norm_num [TaylorA.eta]) I.scale_pos,?_⟩
    intro y hy
    exact ⟨hG y hy,CertA.all_prefixes (hG y hy).1⟩
  | product20 =>
    obtain ⟨G,hG⟩ := branch_of_data .product20 Boundary31.box Boundary31.target
      Boundary31.eta Boundary31.eb Boundary31.rb Boundary31.lb Boundary31.r Boundary31.fc Boundary31.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      center_B_eq jac_B_eq
      bounds33_B_ok.1 bounds33_B_ok.2.1 bounds33_B_ok.2.2
      (target_eq _ (fun _ => rfl))
    refine ⟨Boundary31.box,scaled Boundary31.eta,G,div_pos (by norm_num [Boundary31.eta]) I.scale_pos,?_⟩
    intro y hy
    exact ⟨hG y hy,CertB.all_prefixes (hG y hy).1⟩
  | product24 =>
    obtain ⟨G,hG⟩ := branch_of_data .product24 TaylorC.box TaylorC.target
      TaylorC.eta TaylorC.eb TaylorC.rb TaylorC.lb TaylorC.rnum TaylorC.fc TaylorC.ji
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (center_eq_of_list .product24 TaylorC.box TaylorC.fc TaylorC.center_list_eq)
      (fastJet_slope_eq .product24 TaylorC.box TaylorC.ji TaylorC.fastJet_slopes_eq)
      TaylorC.bounds33_ok.1 TaylorC.bounds33_ok.2.1 TaylorC.bounds33_ok.2.2
      (target_eq _ (fun _ => rfl))
    refine ⟨TaylorC.box,scaled TaylorC.eta,G,div_pos (by norm_num [TaylorC.eta]) I.scale_pos,?_⟩
    intro y hy
    exact ⟨hG y hy,CertC.all_prefixes (hG y hy).1⟩

#print axioms allInitialRows
#print axioms target_eq
#print axioms three_regular_branches
end
end MultiplicationBudget.DropUnion.LowFlags
