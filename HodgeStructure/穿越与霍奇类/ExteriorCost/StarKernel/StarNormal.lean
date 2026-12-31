import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace StarKernel

variable {L D : Type*} [AddCommGroup L] [AddCommGroup D]

def probe (q : D → ℤ) (ℓ : D →ₗ[ℤ] ℤ) (a b : ℤ) (x : D) : ℤ :=
  a + ℓ x - b * q x

theorem center (J : Submodule ℤ L) (u : L) (q : D → ℤ) (m : ℤ)
    (f : D →ₗ[ℤ] L) (ℓ : D →ₗ[ℤ] ℤ) (x y : D)
    (hxy : q (x+y) = q x + q y + 1)
    (h : ∀ z, f z - (ℓ z + m * q z) • u ∈ J) : m • u ∈ J := by
  have hz := J.sub_mem (J.add_mem (h x) (h y)) (h (x+y))
  rw [hxy,map_add,map_add] at hz
  convert hz using 1
  simp only [mul_add,mul_one,add_smul]
  abel

theorem primitive (J : Submodule ℤ L) (u : L) (q : D → ℤ) (ℓ : D →ₗ[ℤ] ℤ)
    (a b : ℤ) (x y : D) (h0 : q 0 = 0) (hxy : q (x+y) = q x + q y + 1)
    (hdiv : ∃ (c d : ℤ) (z : D), c*a + d*b + ℓ z = 1)
    (h : ∀ z, probe q ℓ a b z • u ∈ J) : u ∈ J := by
  have ha : a • u ∈ J := by simpa [probe,h0] using h 0
  have hb : b • u ∈ J := by
    have hz := J.sub_mem (J.add_mem (h x) (h y)) (J.add_mem (h (x+y)) ha)
    unfold probe at hz
    rw [hxy,map_add] at hz
    convert hz using 1
    simp only [mul_add,mul_one,add_smul,sub_smul]
    abel
  obtain ⟨c,d,z,hz⟩ := hdiv
  have hp : ℓ z • u ∈ J := by
    have hk := J.add_mem (J.sub_mem (h z) ha) (J.smul_mem (q z) hb)
    unfold probe at hk
    convert hk using 1
    rw [smul_smul,mul_comm (q z),sub_smul,add_smul]
    abel
  have hu := J.add_mem (J.add_mem (J.smul_mem c ha) (J.smul_mem d hb)) hp
  rw [smul_smul,smul_smul,← add_smul,← add_smul,hz,one_smul] at hu
  exact hu

theorem normal (J : Submodule ℤ L) (u : L) (q : D → ℤ) (ℓ : D →ₗ[ℤ] ℤ)
    (a b : ℤ) (x y : D) (h0 : q 0 = 0) (hxy : q (x+y) = q x + q y + 1)
    (hdiv : ∃ (c d : ℤ) (z : D), c*a + d*b + ℓ z = 1)
    (h : ∀ t, ∃ (f : D →ₗ[ℤ] L) (l : D →ₗ[ℤ] ℤ),
      ∀ z, f z - (l z + probe q ℓ a b t * q z) • u ∈ J) : u ∈ J := by
  apply primitive J u q ℓ a b x y h0 hxy hdiv
  intro t
  obtain ⟨f,l,hf⟩ := h t
  exact center J u q _ f l x y hxy hf

end StarKernel
