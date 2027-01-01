import HodgeWindowAssign

namespace HodgeWindow

variable {K : Type*} [Field K] {I : Type*} [Fintype I]
  {B : Type*} (q : B → ℕ)

theorem exact_cost [Nonempty I] [Fintype B] :
    (∃ z : Slot q → I → K, Function.Injective (rows q z)) ↔
    Fintype.card I + 1 ≤ ∑ j, q j ∧ ∃ b, 2 ≤ q b := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨count_needed q z hz, depth_needed q z hz⟩
  · rintro ⟨count,b,depth⟩
    exact fill_slots q b depth count

def plain (z : Slot q → I → K) : (I → K) →ₗ[K] (Slot q → K) where
  toFun x s := pairing (z s) x
  map_add' x y := funext (fun s => pairing_add (z s) x y)
  map_smul' c x := funext (fun s => pairing_smul (z s) x c)

theorem plain_cost [Nonempty I] [Fintype B] :
    (∃ z : Slot q → I → K, Function.Injective (plain q z)) ↔
    Fintype.card I ≤ ∑ j, q j := by
  classical
  rw [← slot_sum]
  constructor
  · rintro ⟨z, h⟩
    have he := LinearMap.finrank_le_finrank_of_injective h
    rwa [Module.finrank_pi, Module.finrank_pi] at he
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    let z : Slot q → I → K := fun s => coord (Function.invFun f s)
    refine ⟨z, fun x y hxy => funext ?_⟩
    intro i
    have hh : pairing (z (f i)) x = pairing (z (f i)) y := congrFun hxy (f i)
    simpa [z, Function.leftInverse_invFun f.injective i, coord_eval] using hh

end HodgeWindow
