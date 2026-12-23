module

public import StructureCompetition.SevenMarks.Inverse
public import StructureCompetition.PencilSelection.WeakDrops
public import StructureCompetition.PencilSelection.PairTranslation

/-! SEVEN-MARK-MAX §§1,3. From the 43 ordinary coefficients to the complete polynomial. -/
@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {d : Data} {m n : Marking}

theorem Data.centered (d : Data) (hh : d.P.h ≠ 0) :
    d.Y.Monic ∧ d.Y.natDegree = 44 ∧ d.Y.coeff 43 = 0 := by
  obtain ⟨hm,hd⟩ := d.output_degree hh
  obtain ⟨hs,hf,hg⟩ := d.weak hh
  have upper : d.F ∈ alignedRows 6 0 := by
    have eq := (alignedRows 6 0).add_mem
      (aligned_mono (i:=5) (j:=6) (by decide) (weak_head_F hs hf))
      (aligned_mul (i:=3) (j:=3) (by decide) (by decide) d.P.topBlock.1 d.P.topBlock.1)
    rwa [sub_add_cancel] at eq
  have lower : d.G ∈ alignedRows 5 0 := by
    have eq := (alignedRows 5 0).add_mem
      (aligned_mono (i:=4) (j:=5) (by decide) (weak_head_G hs hg))
      (aligned_mul (i:=3) (j:=2) (by decide) (by decide) d.P.topBlock.1 d.P.octBlock.1)
    rwa [sub_add_cancel] at eq
  have top := aligned_mul (i:=6) (j:=5) (by decide) (by decide) upper lower
  have he := (aligned_iff.mp top).2
  have old := (bounded_V _ _ (old_value_mem d.P d.oldY)).trans_lt (show 12 < 43 by decide)
  refine ⟨hm,hd,?_⟩
  rw [Y,coeff_add,coeff_eq_zero_of_natDegree_lt old,add_zero]
  simpa only [mul_zero,zero_mul] using he

theorem Data.equal_target (hh : d.P.h ≠ 0) {p : ℝ[X]} (mp : p.Monic)
    (deg : p.natDegree = 44) (ct : p.coeff 43 = 0)
    (eq : d.ordinary = fun i => p.coeff i.val) : d.Y = p := by
  obtain ⟨m,k,c⟩ := d.centered hh
  ext i
  by_cases h : i < 43
  · exact congrFun eq ⟨i,h⟩
  rcases (show i = 43 ∨ i = 44 ∨ 44 < i by omega) with rfl|rfl|hi
  · exact c.trans ct.symm
  · have a : d.Y.coeff 44 = 1 := by rw [←k,m.coeff_natDegree]
    have b : p.coeff 44 = 1 := by rw [←deg,mp.coeff_natDegree]
    exact a.trans b.symm
  rw [coeff_eq_zero_of_natDegree_lt (by omega : d.Y.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]

abbrev AllRows := Fin 45 → ℝ
def rows44 (p : ℝ[X]) : AllRows := fun i => p.coeff i
def shift44 (x : AllRows) := -(x 43/x 44)/44

def toTarget (x : AllRows) : Target := fun i =>
  ∑ j ∈ Finset.range (44-i.val+1), ((j+i.val).choose i.val : ℝ) *
    (x 44)⁻¹ * x ⟨(j+i.val)%45,Nat.mod_lt _ (by decide)⟩ * shift44 x ^ j

theorem target_analytic (x : AllRows) (h : x 44 ≠ 0) : AnalyticAt ℝ toTarget x := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply ContDiffAt.analyticAt
  unfold toTarget shift44
  fun_prop (disch := assumption)

theorem translated_target {p : ℝ[X]} (d : p.natDegree = 44) :
    toTarget (rows44 p) =
      fun i => (taylor (shift44 (rows44 p)) (monicAt 44 p)).coeff i.val := by
  obtain ⟨_,hd⟩ := monicAt_row d (by decide)
  funext i
  rw [translated_row hd.le]
  apply Finset.sum_congr rfl
  intro j hj
  have small : j + i.val < 45 := by have := Finset.mem_range.mp hj;omega
  simp only [monicAt,coeff_C_mul,rows44,Nat.mod_eq_of_lt small,show (44:Fin 45).val = 44 by rfl]
  ring

end
end StructureCompetition.SevenMarks
