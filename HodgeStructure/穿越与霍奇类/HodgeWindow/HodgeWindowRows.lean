import HodgeWindowJets

namespace HodgeWindow

variable {K : Type*} [Field K] {I : Type*} [Fintype I]
  {B : Type*} (q : B → ℕ)

theorem pairing_add (u v w : I → K) :
    pairing u (v+w) = pairing u v + pairing u w := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_smul (u v : I → K) (c : K) :
    pairing u (c • v) = c * pairing u v := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

/-- The scalar coordinate absorbs the nonzero factor -1/2 in
period coordinates. -/
def rows (z : Slot q → I → K) : (K × (I → K)) →ₗ[K] (Slot q → K) where
  toFun x s := pairing (z s) x.2 + x.1 * quadratic q z s
  map_add' x y := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, pairing_add, add_mul]
    ring
  map_smul' c x := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, pairing_smul]
    ring

theorem slot_sum [Fintype B] : Fintype.card (Slot q) = ∑ b, q b := by
  simp [Slot, Fintype.card_sigma]

theorem count_needed [Fintype B] (z : Slot q → I → K)
    (hinj : Function.Injective (rows q z)) :
    Fintype.card I + 1 ≤ ∑ b, q b := by
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Module.finrank_pi, slot_sum] at h
  omega

end HodgeWindow
