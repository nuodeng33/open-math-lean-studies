import MirrorAverage
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]


structure Signed (ι : Type) where
  perm : Equiv.Perm ι
  face : ι → ℤˣ

variable {ι : Type}

@[ext] theorem signed_ext {s t : Signed ι} (h : s.perm = t.perm)
    (e : ∀ i, s.face i = t.face i) : s = t := by
  cases s
  cases t
  exact congrArg₂ Signed.mk h (funext e)

instance : Group (Signed ι) where
  mul s t := ⟨s.perm * t.perm,fun i => s.face (t.perm i) * t.face i⟩
  one := ⟨1,fun _ => 1⟩
  inv s := ⟨s.perm⁻¹,fun i => (s.face (s.perm.symm i))⁻¹⟩
  mul_assoc a b c := by
    apply signed_ext
    · exact mul_assoc a.perm b.perm c.perm
    · intro i
      exact mul_assoc (a.face (b.perm (c.perm i))) (b.face (c.perm i)) (c.face i)
  one_mul a := by
    apply signed_ext
    · exact one_mul a.perm
    · exact fun i => one_mul (a.face i)
  mul_one a := by
    apply signed_ext
    · exact mul_one a.perm
    · exact fun i => mul_one (a.face i)
  inv_mul_cancel a := by
    apply signed_ext
    · exact inv_mul_cancel a.perm
    · intro i
      change (a.face (a.perm.symm (a.perm i)))⁻¹ * a.face i = 1
      rw [Equiv.symm_apply_apply,inv_mul_cancel]

variable [Fintype ι] [DecidableEq ι]

def pairEquiv : Signed ι ≃ (Equiv.Perm ι × (ι → ℤˣ)) :=
  ⟨fun s => (s.perm,s.face),fun z => ⟨z.1,z.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (Signed ι) := Fintype.ofEquiv _ pairEquiv.symm

def sign : Signed ι →* ℤˣ where
  toFun s := Equiv.Perm.sign s.perm * ∏ i, s.face i
  map_one' := by
    change Equiv.Perm.sign (1 : Equiv.Perm ι) * ∏ _ : ι, (1 : ℤˣ) = 1
    simp
  map_mul' s t := by
    change Equiv.Perm.sign (s.perm * t.perm) * (∏ i, s.face (t.perm i) * t.face i) =
      (Equiv.Perm.sign s.perm * ∏ i, s.face i) * (Equiv.Perm.sign t.perm * ∏ i, t.face i)
    rw [map_mul,Finset.prod_mul_distrib,Equiv.prod_comp t.perm s.face]
    ac_rfl

def signedChar (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] : Signed ι →* K :=
   ((Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ : ℤˣ →* ℤ)).comp sign

omit [CharZero K] in
theorem signedSquare (s : Signed ι) :
    signedChar K ι s * signedChar K ι s = 1 := by
  change (Int.castRingHom K) (sign s : ℤ) * (Int.castRingHom K) (sign s : ℤ) = 1
  rw [←map_mul,←Units.val_mul,Int.units_mul_self,Units.val_one,map_one]


end ProjectSign
