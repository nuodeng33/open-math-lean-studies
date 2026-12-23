module

public import StructureCompetition.Physical45.LowWeights

/-! The four compensating raw coefficients agree exactly with the normalized error. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Ambient} {r B : ℝ} {z : Marks45.Chart}

lemma numeric {a b c l d s : ℝ} (hs : s ≠ 0) (hd : (a-b)/s = d) (he : c = s*l) :
    b+s*(d-l) = (a-c)/s*s := by
  rw [div_mul_cancel₀ _ hs,he]
  linarith only [(div_eq_iff hs).mp hd]

theorem coefficient_exact (y : Center) (hg : y.Good P r B) (hr : r ≠ 0) (i : Fin 45) :
    coefficient y (y.factors (P,r)) z i =
      weightAt y.a y.b y.c (y.scale P r) (y.adjust P r z) i *
        y.scale P r ^ (i.val%4) := by
  have he := y.weight_eq hg.regular hr hg.leading i
  rw [map_sub] at he
  have hh : entry y.a y.b y.c i (y.unadjusted (y.scale P r) z) =
      y.scale P r ^ (i.val%4) * outputForm.slot i (y.tableAt (y.scale P r)) z :=
    output_entry y.a y.b y.c (y.scale P r) z i
  rw [weightAt,Center.adjust,map_sub]
  exact numeric (pow_ne_zero _ (y.scale_ne hg.regular hr)) he hh

theorem correction_exact (y : Center) (hg : y.Good P r B) (hr : r ≠ 0)
    (hz : y.isRoot P r z) :
    correction y (y.factors (P,r)) z = y.adjust P r z := by
  have hτ := y.scale_ne hg.regular hr
  have ha : active y.a y.b y.c (y.scale P r) (y.adjust P r z) = 0 := by
    rw [Center.adjust,active_sub,sub_eq_zero]
    exact ((y.root_iff hτ).mp hz).symm
  refine Eq.trans ?_ (active_kernel hτ (y.adjust_degree hg.leading z) ha).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficient_exact y hg hr,scaled_eq,smul_smul,smul_eq_C_mul]
  rfl

end
end StructureCompetition.Physical45.Weights
