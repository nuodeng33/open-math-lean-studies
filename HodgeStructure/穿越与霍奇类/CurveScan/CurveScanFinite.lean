import CurveScanIntegral
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-! A finite orbit can be read off from one congruence subgroup. -/
namespace CurveScan
variable {I G : Type*} [Finite I] [Group G] [DistribMulAction G (I → ℤ)]

theorem box (v : I → ℤ) (h : (MulAction.orbit G v).Finite) :
    ∃ B : ℕ, ∀ g : G, ∀ i, -(B:ℤ) ≤ (g • v) i ∧ (g • v) i ≤ B := by
  let f := fun z : (I → ℤ) × I => (z.1 z.2).natAbs
  have hfin := (h.prod (Set.finite_univ (α := I))).image f
  obtain ⟨b,hb⟩ := hfin.bddAbove
  refine ⟨b, fun g i => ?_⟩
  have e : ((g • v) i).natAbs ≤ b :=
    hb (Set.mem_image_of_mem f (show (g • v,i) ∈ MulAction.orbit G v ×ˢ Set.univ from
      ⟨⟨g,rfl⟩,Set.mem_univ i⟩))
  omega

omit [Finite I] in
def linear (g : G) : (I → ℤ) →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun x => g • x) (fun x y => smul_add g x y)

theorem finite_fixes (v : I → ℤ) (h : (MulAction.orbit G v).Finite) (g : G)
    (hc : congruent (linear (I:=I) g)) :
    g • v = v := by
  obtain ⟨b,hb⟩ := box v h
  let u : ℕ → I → ℤ := fun n => (g^n) • v
  have hs : ∀ n, u (n+1) = linear g (u n) := by
    intro n
    change g ^ (n+1) • v = g • (g^n • v)
    rw [pow_succ',mul_smul]
  have he := stationary (linear g) hc u hs b (fun n => hb (g^n)) 1
  simpa [u] using he

theorem fixed_test (H : Subgroup G) [H.FiniteIndex]
    (hn : ∀ g : H, congruent (linear (I:=I) g.val)) (v : I → ℤ) :
    (MulAction.orbit G v).Finite ↔ ∀ g : H, g.val • v = v := by
  constructor
  · exact fun h g => finite_fixes v h g.val (hn g)
  · intro h
    apply from_subgroup H v
    apply (Set.finite_singleton v).subset
    rintro _ ⟨g,rfl⟩
    exact Set.mem_singleton_iff.mpr (h g)

end CurveScan
