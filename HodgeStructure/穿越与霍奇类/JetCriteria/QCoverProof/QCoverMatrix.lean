import QCoverForm

namespace QCover
namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

def pencil (a b c d : K) : Module.End K V :=
  a • (1 : Module.End K V) + b • D.i + c • D.j + d • (D.i.comp D.j)

variable [CharZero K]

theorem line (x y : D.M) (a b c d : K) :
    D.pencil a b c d (D.assemble (x,y)) =
      D.assemble ((a+b*D.z) • x + (-c-d*D.z) • y,
                  (c-d*D.z) • x + (a-b*D.z) • y) := by
  change D.pencil a b c d ((x:V)+D.j y) = _
  simp only [pencil, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, one_apply_eq_self, map_add,D.first,D.second,D.jj,map_neg]
  change _ = (((a+b*D.z) • x + (-c-d*D.z) • y : D.M):V) +
    D.j (((c-d*D.z) • x + (a-b*D.z) • y : D.M):V)
  simp only [Submodule.coe_add,Submodule.coe_smul,map_add,map_smul]
  simp only [add_smul,sub_smul,neg_smul,mul_smul,smul_neg]
  abel

theorem table (A B C E : K) :
    ∃ a b c d : K,
     a+b*D.z=A ∧ -c-d*D.z=B ∧ c-d*D.z=C ∧ a-b*D.z=E := by
  refine ⟨(A+E)/2, (E-A)/2*D.z, (C-B)/2, (B+C)/2*D.z, ?_⟩
  rw [mul_assoc _ D.z D.z,D.zz,mul_assoc _ D.z D.z,D.zz]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Every matrix on the two coefficient slots comes from a single
linear combination of the four graph operators on the original space. -/
theorem fullMatrix (A B C E : K) :
    ∃ a b c d : K, ∀ x y : D.M,
      D.pencil a b c d (D.assemble (x,y)) =
        D.assemble (A • x + B • y,C • x + E • y) := by
  obtain ⟨a,b,c,d,hA,hB,hC,hE⟩ := D.table A B C E
  refine ⟨a,b,c,d,fun x y => ?_⟩
  rw [D.line,hA,hB,hC,hE]

end Data
end QCover
