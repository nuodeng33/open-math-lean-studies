import AffinePrefixDegree24
import AffinePrefixArmUnique
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section
theorem normalize24_necessity {Y W : ℝ[X]} (root : RootAtInfinity 12 Y W)
    (dim : Y.natDegree=24) (mon : Y.Monic) (θ' : Parameters)
    (hR : (W^2-Y).coeff 11≠0) (h : runs θ' 2 Y) :
    ∃ t > 0, missing θ' (upperArm (H24 Y W t))=0 ∧
      missing θ' (lowerRemainder (H24 Y W t))=0 := by
  obtain ⟨M,N,hs⟩ := (elimination θ' (by omega) mon).mp h
  obtain ⟨mm,mlo,mhi,mdeg,hn,hzero,hB⟩ := hs
  have md : M.natDegree=12 := by omega
  have hN : N.coeff 6≠0 := by
    intro e
    have e2 := sextic_zero root mm md (by decide) (space_bound _ _ hn)
      (space_bound _ _ hB) (show Y=M^2-N^2+(Y-(M^2-N^2)) by ring) e
    exact hR e2.2.1
  let a := N.coeff 6
  have f := (show squareData θ' Y M N from ⟨mm,mlo,mhi,mdeg,hn,hzero,hB⟩).toFilter (s:=12) (by simpa using dim) root hN
  let t := (a^2)⁻¹
  have ht : 0<t := inv_pos.mpr (sq_pos_of_ne_zero hN)
  let n := scaledArm N a
  let D := scaledRoot M W a
  have de : D=C (1/2) := f.rows.twelve
  obtain ⟨hn',hj⟩ := (tests_iff root (by decide) (by decide) f.rows).mp f.tests
  have j := (omit_square f.rows (by decide)).mp hj
  have eq : shortComparison a Y W D n=H24 Y W t-n^2 := by
    unfold shortComparison H24 t
    have two : C (2:ℝ)*C (1/2:ℝ)=1 := by rw [←map_mul];norm_num
    have cross : C 2*W*C (1/2:ℝ)=W := by rw [show C 2*W*C (1/2:ℝ)=(C 2*C (1/2:ℝ))*W by ring,two,one_mul]
    rw [de,cross]
    ring
  change shortComparison a Y W D n ∈ space θ' at j
  rw [eq] at j
  have cap := space_bound _ _ j
  have ne : n=upperArm (H24 Y W t) := upperArm_unique f.rows.unit f.rows.six f.zero cap
  change n∈space θ' at hn'
  rw [ne] at hn' j
  obtain ⟨hm,hd⟩ := H24_head root t
  exact ⟨t,ht,(arm_rows_iff θ' _ hd hm).mp ⟨hn',j⟩⟩
#print axioms normalize24_necessity
end
end StructureCompetition.PrefixFamilies
