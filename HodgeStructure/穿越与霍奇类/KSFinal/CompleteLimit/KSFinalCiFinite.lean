import KSFinalCiOutcome

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair
variable (R : Pair G V)

theorem list_reads {ι : Type*} (g : ι → G)
    (h : R.van = AddSubgroup.closure (Set.range (fun i ↦ g i • R.sphere)))
    (φ : V →+ M)
    (ha : ∀ i, φ (g i • R.torus) ∈ S)
    (hb : ∀ i, φ ((g i * R.wind) • R.torus) ∈ S) :
    ∀ v ∈ R.van, φ v ∈ S := by
  rw [h]
  intro v hv
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hx⟩ := hx
    change g i • R.sphere = x at hx
    rw [← hx, R.two_reads, map_sub]
    exact S.sub_mem (hb i) (ha i)
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ ih jk => rw [map_add]; exact S.add_mem ih jk
  | neg _ _ ih => rw [map_neg]; exact S.neg_mem ih

/-- Arbitrary finitely detected free quotient of the coefficient group.
One can also use an infinite list of separating characters. -/
theorem residual {ι : Type*} (Q : AddSubgroup M) (φ : V →+ M)
    (χ : ι → M →+ ℤ) (sep : ∀ z, (∀ i, χ i z = 0) → z ∈ Q)
    (h : ∀ i, (orbit G ((χ i).comp φ)).Finite) :
    ∀ v ∈ R.van, φ v ∈ Q :=
  fun v hv ↦ sep _ (fun i ↦ finite_orbit R _ (h i) v hv)

theorem hidden (φ : V →+ M) {v : V} (hv : v ∈ R.van) (h : φ v ≠ 0) :
    ∃ g : G, φ (g • R.torus) ≠ 0 := by
  by_contra! hn
  exact h (R.vanishing φ hn v hv)

theorem costed {I : Type*} (Q : I → AddSubgroup M) (base : M → V →+ M)
    (hbase : ∀ z v, base z v = R.q v R.sphere • z)
    (z : M) (i : I) : (∀ g : G, base z (g • R.torus) ∈ Q i) ↔ z ∈ Q i := by
  rw [R.reads]
  simp only [hbase]
  exact R.primitive z

end Pair

end CompleteLimit
end KSFinal
