import ResidueFrameTwist
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace ResidueFrame

variable {k a : ℕ} {K R : Type*} [Field K] [Ring R] [Algebra K R] {z : K}

def labels (k : ℕ) (z : K) : Fin k → K := fun i => z^i.val

theorem labels_inj (h : IsPrimitiveRoot z a) (hk : k≤a) :
    Function.Injective (labels k z) := by
  intro i j he
  exact Fin.ext (h.pow_inj (i.isLt.trans_le hk) (j.isLt.trans_le hk) he)

theorem labels_pow (h : IsPrimitiveRoot z a) (i : Fin k) : labels k z i ^a=1 := by
  rw [labels,← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]

theorem labels_nonzero (h : IsPrimitiveRoot z a) (hk : k<a) (hk₀ : k≠0) :
    (∑ i, labels k z i)≠0 := by
  intro hh
  change (∑ i : Fin k, z^i.val)=0 at hh
  rw [Fin.sum_univ_eq_sum_range (fun j => z^j) k] at hh
  have u := geom_sum_mul z k
  rw [hh,zero_mul] at u
  exact h.pow_ne_one_of_pos_of_lt hk₀ hk (sub_eq_zero.mp u.symm)

theorem short_nil (h : IsPrimitiveRoot z a) (hk : k≤a) {B : R} (hb : B^a=0) :
    twist (labels k z) B ^a=0 :=
  twist_nil (labels_inj h hk) (labels_pow h) hb

theorem short_zero (c : Fin k → K) (i j : Fin k) :
    twist c (0:R) i j = if j.val+1=i.val then 1 else 0 := by
  simp [twist,block_entry]

end ResidueFrame
