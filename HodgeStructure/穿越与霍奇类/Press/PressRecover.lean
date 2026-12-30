import PressReverse
import Mathlib.Tactic.Abel

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable [Fintype V] {L : Submodule K (Matrix V V K)}
variable (U : Matrix V I K) (D : Matrix I V K)

def observe (L : Submodule K (Matrix V V K)) : Submodule K (Matrix I I K) where
  carrier := {X | ∃ a : K, ∃ A ∈ L, X = a • 1 + D*A*U}
  zero_mem' := ⟨0,0,L.zero_mem,by simp⟩
  add_mem' := by
    rintro X Y ⟨a,A,ha,rfl⟩ ⟨b,B,hb,rfl⟩
    refine ⟨a+b,A+B,L.add_mem ha hb,?_⟩
    rw [add_smul,Matrix.mul_add,Matrix.add_mul,add_add_add_comm]
  smul_mem' := by
    rintro c X ⟨a,A,ha,rfl⟩
    refine ⟨c*a,c • A,L.smul_mem c ha,?_⟩
    rw [smul_add,smul_smul,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype I] in
theorem unital : 1 ∈ observe U D L :=
  ⟨1,0,L.zero_mem,by simp⟩

omit [Fintype I] in
theorem raw {A : Matrix V V K} (ha : A ∈ L) : D*A*U ∈ observe U D L :=
  ⟨0,A,ha,by simp⟩

omit [Fintype I] in
theorem includeTests {s : Set (Matrix V V K)} (ha : ∀ A ∈ s, A ∈ L) :
    tests U D s ≤ observe U D L := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨A,hA,rfl⟩)
  · exact unital U D
  · exact raw U D (ha _ hA)

theorem automatic (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L) :
    jordan (observe U D L) := by
  rintro _ ⟨a,A,ha,rfl⟩ _ ⟨b,B,hb,rfl⟩
  obtain ⟨Z,hz,hz'⟩ := compressPair U D hu hc h1 ha hb
  refine ⟨a*b+b*a,a • B+b • A+(a • B+b • A)+Z,?_,?_⟩
  · have h := L.add_mem (L.smul_mem a hb) (L.smul_mem b ha)
    exact L.add_mem (L.add_mem h h) hz
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_one,smul_add,smul_smul,add_smul,hz']
  abel

theorem output [CharZero K] (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (hx : X ∈ observe U D L) : U*X*D ∈ L := by
  obtain ⟨a,A,ha,rfl⟩ := hx
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  exact L.add_mem (L.smul_mem a h1) (liftTest U D hu hc h1 ha)

end
end SignedBlocks
