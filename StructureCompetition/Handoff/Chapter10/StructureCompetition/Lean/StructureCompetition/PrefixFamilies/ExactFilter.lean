module

public import StructureCompetition.PrefixFamilies.HighTests
public import StructureCompetition.PrefixFamilies.Elimination

/-! PREFIX-CONTACT §3. On the nonzero sextic branch, the row tests are necessary and sufficient. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {s : ℕ} {θ : Parameters} {Y W M N n D : ℝ[X]} {a : ℝ}

structure FilterData (θ : Parameters) (s : ℕ) (Y W : ℝ[X]) (a : ℝ) (n D : ℝ[X]) : Prop where
  nz : a ≠ 0
  rows : Correction s W n D
  zero : n.coeff 0 = 0
  tests : LowTests θ n (discrepancy a Y W D n)

theorem squareData.toFilter (ds : squareData θ Y M N) (dim : Y.natDegree = 2*s)
    (root : RootAtInfinity s Y W) (ha : N.coeff 6 ≠ 0) :
    FilterData θ s Y W (N.coeff 6) (scaledArm N (N.coeff 6)) (scaledRoot M W (N.coeff 6)) := by
  obtain ⟨mon,low,high,deg,hn,zero,hb⟩ := ds
  have md : M.natDegree = s := by omega
  rw [md] at low high
  have eq : Y = M^2-N^2+(Y-(M^2-N^2)) := by ring
  have h := correction root mon md low high (space_bound _ _ hn) (space_bound _ _ hb) eq ha
  refine ⟨ha,h,?_,(tests_iff root low high h).mpr ⟨mul_C_mem _ hn,?_⟩⟩
  · rw [scaledArm,coeff_C_mul,zero,mul_zero]
  rw [residual_equation ha eq]
  exact (space θ).neg_mem (mul_C_mem _ hb)

theorem FilterData.toSquare (d : FilterData θ s Y W a n D) (dim : Y.natDegree = 2*s)
    (root : RootAtInfinity s Y W) (low : 10 ≤ s) (high : s ≤ 12) :
    squareData θ Y (W+C (a^2)*D) (C a*n) ∧ (C a*n).coeff 6 ≠ 0 := by
  have short : (C (a^2)*D).natDegree < W.natDegree :=
    (natDegree_C_mul_le ..).trans_lt (d.rows.short.trans_lt (by rw [root.degree];omega))
  have md := (natDegree_add_eq_left_of_natDegree_lt short).trans root.degree
  obtain ⟨hn,hj⟩ := (tests_iff root low high d.rows).mp d.tests
  refine ⟨⟨root.monic.add_of_left (degree_lt_degree short),by omega,by omega,by omega,
    mul_C_mem _ hn,?_,?_⟩,?_⟩
  · rw [coeff_C_mul,d.zero,mul_zero]
  · have eq : Y - ((W+C (a^2)*D)^2 - (C a*n)^2) =
        -(C (a^2)*discrepancy a Y W D n) := by
      linear_combination (reverse_equation (Y := Y) (W := W) (n := n) (D := D) d.nz)
    rw [eq]
    exact (space θ).neg_mem (mul_C_mem _ hj)
  have head : n.coeff 6 = 1 := by rw [← d.rows.six,d.rows.unit.coeff_natDegree]
  rw [coeff_C_mul,head,mul_one]
  exact d.nz

theorem filter_iff (dim : Y.natDegree = 2*s) (root : RootAtInfinity s Y W)
    (low : 10 ≤ s) (high : s ≤ 12) :
    (∃ M N, squareData θ Y M N ∧ N.coeff 6 ≠ 0) ↔
      ∃ a n D, FilterData θ s Y W a n D := by
  constructor
  · rintro ⟨M,N,h,ha⟩
    exact ⟨_,_,_,h.toFilter dim root ha⟩
  rintro ⟨a,n,D,h⟩
  exact ⟨_,_,h.toSquare dim root low high⟩

theorem FilterData.realize (d : FilterData θ s Y W a n D)
    (dim : Y.natDegree = 2*s) (root : RootAtInfinity s Y W)
    (low : 10 ≤ s) (high : s ≤ 12) (mon : Y.Monic) : runs θ 2 Y :=
  (elimination θ (by omega) mon).mpr ⟨_,_,(d.toSquare dim root low high).1⟩

end
end StructureCompetition.PrefixFamilies
