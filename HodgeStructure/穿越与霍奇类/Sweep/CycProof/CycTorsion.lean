import CycGrid
import Mathlib.GroupTheory.Torsion

/-! The whole torsion group of an ambient quotient, with no assumption that
    the ambient group is finitely generated or exhausted by the visible rows. -/
namespace CycTorsion
open CycQuot CycGrid
variable {N : ℕ} [NeZero N] {I R U V : Type*}
  [AddCommGroup R] [AddCommGroup U] [AddCommGroup V]

structure Tower (B : Board N R I) (U V : Type*) [AddCommGroup U] [AddCommGroup V] where
  base : AddSubgroup U
  pull : U →+ V
  basis : (I → rows N) →+ V
  lift : (I → rows N) →+ U
  pullLift : ∀ a, pull (lift a) = basis a
  inj : Function.Injective pull
  free : ∀ (n : ℕ), 0 < n → Function.Injective (fun v : V => n • v)
  tests : ∀ (n : ℕ), 0 < n → ∀ a v, n • v = basis a → ∃ b, n • b = a
  compact : ∀ x, x ∈ base → ∃ a, pull x = basis a
  desc : ∀ a, lift a ∈ base ↔ B.admits a

namespace Tower
variable {B : Board N R I} (T : Tower B U V)

def send : (I → rows N) →+ (U ⧸ T.base) :=
  (QuotientAddGroup.mk' T.base).comp T.lift

theorem kernel : T.send.ker = B.actual := by
  ext a
  rw [AddMonoidHom.mem_ker]
  change QuotientAddGroup.mk' T.base (T.lift a) = 0 ↔ B.admits a
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,T.desc]

theorem killed (a : I → rows N) : N • T.send a = 0 := by
  rw [← map_nsmul,← AddMonoidHom.mem_ker,T.kernel,B.actualKer,AddMonoidHom.mem_ker,
    map_nsmul]
  funext i
  simp [nsmul_eq_mul]

theorem fromMultiple {x : U} {n : ℕ} (hn : 0 < n) (hx : n • x ∈ T.base) :
    ∃ a, T.lift a = x := by
  obtain ⟨a,ha⟩ := T.compact (n • x) hx
  rw [map_nsmul] at ha
  obtain ⟨b,hb⟩ := T.tests n hn a (T.pull x) ha
  refine ⟨b, T.inj (T.free n hn ?_)⟩
  change n • T.pull (T.lift b) = n • T.pull x
  rw [T.pullLift,← map_nsmul,hb,ha]

theorem whole : AddCommGroup.torsion (U ⧸ T.base) = T.send.range := by
  ext y
  rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero,AddMonoidHom.mem_range]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective T.base y
    rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨a,rfl⟩ := T.fromMultiple hn h
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨N,NeZero.pos N,T.killed a⟩

noncomputable def equiv :
    AddCommGroup.torsion (U ⧸ T.base) ≃+ (I → ZMod N) := by
  rw [T.whole]
  apply (QuotientAddGroup.quotientKerEquivRange T.send).symm.trans
  have liftKer (H : AddSubgroup (I → rows N)) (e : H = B.actual) :
      ((I → rows N) ⧸ H) ≃+ (I → ZMod N) := by
    rw [e]
    exact B.quotient
  exact liftKer T.send.ker T.kernel

theorem result :
    Nonempty (AddCommGroup.torsion (U ⧸ T.base) ≃+ (I → ZMod N)) :=
  ⟨T.equiv⟩

end Tower
end CycTorsion
