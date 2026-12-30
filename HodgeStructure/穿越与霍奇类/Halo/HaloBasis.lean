import HaloSmall
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable (z : Aug k A) (P : Ideal A)
def erase := ((nils z • P).restrictScalars k).mkQ
def columns := (P.restrictScalars k).map (erase z P)

theorem height [FiniteDimensional k A] :
    finrank k (columns z P) = need k (nils z) P := by
  have h := map_rank (erase z P) (P.restrictScalars k)
  have hk : LinearMap.ker (erase z P) = ((nils z • P).restrictScalars k) :=
    Submodule.ker_mkQ _
  have hi : (nils z • P).restrictScalars k ≤ P.restrictScalars k := Submodule.smul_le_right
  rw [hk,inf_eq_right.mpr hi] at h
  exact Nat.eq_sub_of_add_eq h

theorem on_column (a x : A) (hx : x ∈ P) :
    erase z P (a*x) = (z.res a) • erase z P x := by
  rw [←map_smul,Algebra.smul_def (z.res a) x]
  apply sub_eq_zero.mp
  rw [←map_sub,←sub_mul]
  have h : a - algebraMap k A (z.res a) ∈ nils z := by
    rw [central_zero,map_sub,ground,sub_self]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (show (a - algebraMap k A (z.res a))*x ∈ nils z • P from smul_mem_smul h hx)

def table {ι : Type} [Fintype ι] (x : ι → A) : (ι → A) →ₗ[A] A :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

end Mirror
end
end Sections
