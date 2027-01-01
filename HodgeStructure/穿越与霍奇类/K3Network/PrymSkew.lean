import PrymRank

namespace KSPrym

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
variable {W : Submodule k V}
variable (Q : V →ₗ[k] V →ₗ[k] k) (α β : V →ₗ[k] k) (u : V)

def triple (W : Submodule k V) : W →ₗ[k] k × k × k :=
  (α.comp W.subtype).prod
    ((β.comp W.subtype).prod ((Q.flip u).comp W.subtype))

theorem triple_inj
    (per : ∀ z, (∀ v, Q z v = 0) → z = 0)
    (short : ∀ z ∈ W, α z = 0 → β z = 0 → ∀ w ∈ W, Q z w = 0)
    (full : ∀ z, ∃ w ∈ W, ∃ a : k, w + a • u = z) :
    Function.Injective (triple Q α β u W) := by
  intro x y h
  have hz : triple Q α β u W (x-y) = 0 := by rw [map_sub, h, sub_self]
  let z := (x-y).val
  have ha : α z = 0 := congrArg Prod.fst hz
  have hb : β z = 0 := congrArg (fun t => t.2.1) hz
  have hc : Q z u = 0 := congrArg (fun t => t.2.2) hz
  have eq : z = 0 := by
    apply per
    intro v
    obtain ⟨w,hw,a,rfl⟩ := full v
    rw [map_add, map_smul, hc, smul_zero, add_zero]
    exact short z (x-y).property ha hb w hw
  exact sub_eq_zero.mp (Subtype.ext eq)

theorem short_bound [FiniteDimensional k V]
    (per : ∀ z, (∀ v, Q z v = 0) → z = 0)
    (short : ∀ z ∈ W, α z = 0 → β z = 0 → ∀ w ∈ W, Q z w = 0)
    (full : ∀ z, ∃ w ∈ W, ∃ a : k, w + a • u = z) :
    Module.finrank k V ≤ 4 := by
  have inj := triple_inj Q α β u per short full
  have h := LinearMap.finrank_le_finrank_of_injective inj
  have low := extend_bound u full
  simp at h
  omega

end KSPrym