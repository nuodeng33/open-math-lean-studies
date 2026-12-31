import PoleStart

/-! From the finite collection of colon subsystems to a single frame at all orders. -/
namespace PolePowers
open scoped Pointwise
variable {S : Type*} [CommRing S]

namespace Entry
variable {p : Probe S} (u : Entry p)

theorem step (r : ℕ) (hr : r+1 ≤ p.l) (f : Fin p.k → S)
    (ready : u.Ready r (Set.range f)) :
    ∃ g : Fin p.k → S, u.Ready (r+1) (Set.range g) := by
  obtain ⟨B, cut, bd, link⟩ := u.shrink r hr f ready
  let S' := (Set.range f)^2 * B
  have hc : p.Cut S' := u.combine _ _ (p.cutsPow _ ready.1 _ (by decide)) cut
  have hw : ∀ x ∈ S', p.w x ≤ coeff p.k (r+1) * u.γ := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    apply (p.prod a b).trans
    rw [coeff, add_mul, mul_assoc, mul_assoc (_ ^ _) (r+1)]
    exact Nat.add_le_add (weighted _ p.w _ p.one p.prod ready.2.1 2 a ha) (bd b hb)
  obtain ⟨g, hg, wg, ig⟩ := u.pick S' hc _ hw
  refine ⟨g, hg, wg, ?_⟩
  intro j hj
  by_cases h : j ≤ r
  · exact (pow_le_pow_left (ig.trans (preserveOld _ _)) (j+1)).trans (ready.2.2 j h)
  · obtain rfl : j = r+1 := by omega
    exact (pow_le_pow_left ig _).trans (imposeNext (p.E (r+1)) link)

theorem front (r : ℕ) (hr : r ≤ p.l) :
    ∃ f : Fin p.k → S, u.Ready r (Set.range f) := by
  induction r with
  | zero => exact u.beginFrame
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih (by omega)
    exact u.step r hr f hf

include u in
theorem common (bud : p.Budget) :
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ p.L) ∧
      ∀ r, Ideal.span (Set.range f) ^ (r+1) ≤ p.E r := by
  obtain ⟨f, cut, bound, seed⟩ := u.front p.l le_rfl
  have hf : ∀ x ∈ Set.range f, p.w x ≤ p.L :=
    fun a ha ↦ (bound a ha).trans (u.room p.l le_rfl)
  exact ⟨f, cut, hf, p.allPowers _ bud (u.forms _ cut) hf cut seed⟩

include u in
theorem affine (bud : p.Budget) :
    ∃ f : Fin p.k → S, p.Cut (Set.range f) ∧
      (∀ x ∈ Set.range f, p.w x ≤ p.L) ∧
      ∀ H ∈ Ideal.span (Set.range f) ^ 2, ∀ r, H ^ (r+1) ∈ p.E r := by
  obtain ⟨f, cut, bd, all⟩ := u.common bud
  refine ⟨f, cut, bd, ?_⟩
  intro H hH r
  apply all
  have mem : H ∈ Ideal.span (Set.range f) := Ideal.pow_le_self (by decide : 2 ≠ 0) hH
  exact Ideal.pow_mem_pow mem _

end Entry
end PolePowers
