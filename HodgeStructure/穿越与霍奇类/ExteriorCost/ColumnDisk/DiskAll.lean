import DiskCharge
import DiskHom
import DiskCycle

namespace ColumnDisk
variable {A M : Type*} [Ring A] [AddCommGroup M]

theorem bar_level (t : A →+ M) (cyc : ∀ a b, t (a*b) = t (b*a))
    (J F U a b c : A) (l : List A) :
    (-t (a*(J*b-b*J)) + t (J*(-a*b+b*a)) = 0) ∧
    (-t (a*(b*c)) + t ((c*a)*b) = 0) ∧
    (-t ((a*b)*c) + t (a*(b*c)) = 0) ∧
    t ((F*U)*l.prod) =
      t (J*(U*l.prod)) + t ((U*l.prod)*(F-J)) :=
  ⟨one_bar t cyc J a b,two_mid t cyc a b c,two_last t a b c,merge_vec t cyc J F U l⟩

end ColumnDisk
