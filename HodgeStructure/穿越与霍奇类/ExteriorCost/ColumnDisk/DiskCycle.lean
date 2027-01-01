import DiskSign
import Mathlib.Algebra.Module.Basic

namespace ColumnDisk
variable {A M : Type*} [Ring A] [AddCommGroup M]

theorem merge (t : A →+ M) (cyc : ∀ a b, t (a*b) = t (b*a))
    (J F U : A) (a : List A) :
    t (J*(U*a.prod)) +
       (-1 : ℤ)^(signUnits (a.length+1)+signUnits a.length+signUnits 1+a.length)
         • t ((U*a.prod)*(F-J)) =
    t ((F*U)*a.prod) := by
  rw [aw_sign,one_smul,cyc _ (F-J),sub_mul,map_sub,mul_assoc F U]
  abel

theorem merge_vec (t : A →+ M) (cyc : ∀ a b, t (a*b) = t (b*a))
    (J F U : A) (a : List A) :
    t ((F*U)*a.prod) =
      t (J*(U*a.prod)) + t ((U*a.prod)*(F-J)) := by
  simpa only [aw_sign,one_smul] using (merge t cyc J F U a).symm

end ColumnDisk
