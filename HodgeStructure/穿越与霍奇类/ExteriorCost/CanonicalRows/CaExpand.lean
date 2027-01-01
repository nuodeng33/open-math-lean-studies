import CaAnti
import Mathlib.Tactic.Abel

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

theorem collision (s : Finset ι) (w : V) (l : List V) :
    total D s w * letters D s l =
      letters D s (w :: l) + points D s * minor D.pair w (letters D s) [] l := by
  induction l generalizing s with
  | nil => simp [total,letters_cons,letters_nil,minor]
  | cons v l ih =>
    have exp : ∀ i ∈ s, total D s w * (D.odd v i * letters D (s.erase i) l) =
        D.pair w v • (D.pt i * letters D (s.erase i) l) -
        D.odd v i * letters D (s.erase i) (w::l) -
        points D s * (D.odd v i * minor D.pair w (letters D (s.erase i)) [] l) := by
      intro i hi
      rw [← mul_assoc,total_step D s w v hi,sub_mul,smul_mul_assoc,mul_assoc,
        ih,mul_add,← mul_assoc (D.odd v i) (points D _),odd_drop,mul_assoc,sub_add_eq_sub_sub]
    have alt : letters D s (w::v::l) = -letters D s (v::w::l) :=
      slots_neg _ _ _ _ (D.anti w v)

    rw [letters_cons,Finset.mul_sum,Finset.sum_congr rfl exp,Finset.sum_sub_distrib,
        Finset.sum_sub_distrib,← Finset.smul_sum,← points_expand,← letters_cons,
        ← Finset.mul_sum,odd_minor,alt,minor,List.nil_append,List.nil_append,
        mul_sub,mul_smul_comm]
    abel

end CanonicalRows
