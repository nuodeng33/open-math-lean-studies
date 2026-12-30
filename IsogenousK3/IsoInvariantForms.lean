import IsoInvariantSO
import IsoPairs

namespace IsoInvariant

open Finset Iso Function
open scoped Classical

variable {K I : Type*} [Field K]

/-- A multiple of the primitive metric plus a product of line coordinates. -/
def pair (a b : K) (x y : X K) : K :=
  a * (x.2 ⬝ᵥ y.2) + b * x.1 * y.1

def pairLinear (a b : K) (y : X K) : X K →ₗ[K] K where
  toFun x := pair a b x y
  map_add' x z := by simp only [pair, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
  map_smul' c x := by
    simp only [pair, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
    ring

theorem pair_comm (a b : K) (x y : X K) : pair a b x y = pair a b y x := by
  rw [pair, pair, dotProduct_comm x.2 y.2]
  ring

variable [LinearOrder I] (α β : I → I → K) (σ : Matching I)

def part (z : I → X K) (j : I) : K :=
  (if j < σ.val j then pair (α j (σ.val j)) (β j (σ.val j)) (z j) (z (σ.val j)) else 1) *
  (if j = σ.val j then (z j).1 else 1)

theorem part_other (z : I → X K) (i j : I) (x : X K) (hne : j ≠ min i (σ.val i)) :
    part α β σ (update z i x) j = part α β σ z j := by
  rcases lt_trichotomy j (σ.val j) with h | h | h
  · have hj : j ≠ i := by
      rintro rfl
      exact hne (min_eq_left h.le).symm
    have hj' : σ.val j ≠ i := by
      rintro rfl
      exact hne (by rw [twice, min_eq_right h.le])
    simp [part, update_of_ne hj, update_of_ne hj']
  · have hj : j ≠ i := by
      rintro rfl
      exact hne (min_eq_left h.le).symm
    rw [part, part, ite_eq_right h.ge.not_gt, ite_eq_right h.ge.not_gt, update_of_ne hj]
  simp [part, h.ne.symm, h.le.not_gt]

theorem part_owner (z : I → X K) (i : I) :
    ∃ f : X K →ₗ[K] K, ∀ x : X K, part α β σ (update z i x) (min i (σ.val i)) = f x := by
  rcases lt_trichotomy i (σ.val i) with h | h | h
  · refine ⟨pairLinear (α i (σ.val i)) (β i (σ.val i)) (z (σ.val i)), ?_⟩
    intro x
    rw [min_eq_left h.le, part, ite_eq_left h, ite_eq_right h.ne, mul_one, update_self,
      update_of_ne h.ne.symm]
    rfl
  · refine ⟨LinearMap.fst K K (V K), ?_⟩
    intro x
    rw [min_eq_left h.le, part, ite_eq_right h.ge.not_gt, ite_eq_left h, one_mul, update_self]
    rfl
  refine ⟨pairLinear (α (σ.val i) i) (β (σ.val i) i) (z (σ.val i)), ?_⟩
  intro x
  rw [min_eq_right h.le, part, twice, ite_eq_left h, ite_eq_right h.ne, mul_one, update_self,
    update_of_ne h.ne, pair_comm]
  rfl

variable [Fintype I]

def monomial (z : I → X K) : K :=
  (∏ i ∈ edges σ, pair (α i (σ.val i)) (β i (σ.val i)) (z i) (z (σ.val i))) *
    ∏ i ∈ gaps σ, (z i).1

theorem parts (z : I → X K) : monomial α β σ z = ∏ j, part α β σ z j := by
  unfold monomial part edges gaps
  rw [prod_mul_distrib, prod_filter, prod_filter]

theorem single_factor (z : I → X K) (i : I) :
    ∃ f : X K →ₗ[K] K, ∀ x, monomial α β σ (update z i x) = f x := by
  let j := min i (σ.val i)
  obtain ⟨f, hf⟩ := part_owner α β σ z i
  let c := ∏ k ∈ univ.erase j, part α β σ z k
  refine ⟨c • f, ?_⟩
  intro x
  rw [parts, ← mul_prod_erase _ _ (mem_univ j), hf, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  apply prod_congr rfl
  intro k hk
  exact part_other α β σ z i k x (mem_erase.mp hk).1

def pairing : Form K I :=
  MultilinearMap.mk' (monomial α β σ)
    (by
      intro z i x y
      obtain ⟨f, hf⟩ := single_factor α β σ z i
      rw [hf, hf, hf, map_add])
    (by
      intro z i c x
      obtain ⟨f, hf⟩ := single_factor α β σ z i
      rw [hf, hf, map_smul, RingHom.id_apply])

theorem pairing_apply (z : I → X K) : pairing α β σ z = monomial α β σ z := rfl

theorem pairing_fixed : SOFixed (pairing α β σ) := by
  intro g _ hg z
  simp only [pairing_apply, monomial, pair, act, hg]

end IsoInvariant
