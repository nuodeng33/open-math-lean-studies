import JetRecover

/-! Use the two different quotient rings. The nonzero determinant first lives
in the Jacobian ring. The nonisotropic middle product transfers it to S/I. -/
namespace SecondJet
open Matrix

variable {ι R S K T : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing R]
  [Field K] [Algebra K S] [Algebra K R] [CommRing T] {d s : ℕ}
  {t : TraceData K S R d s}

namespace JetInput

variable (u : JetInput t ι)

def C : Matrix ι ι S := Matrix.of fun i j ↦ u.c i j

theorem annihilates (ρ : S →+* T)
    (jacobian : ∀ i, ρ (u.δ i u.F) = 0)
    (z : S) (hz : z ∈ Ideal.span (Set.range u.h)) :
    ρ u.C.det * ρ z = 0 := by
  let V := ρ.mapMatrix u.C
  let w := fun i ↦ ρ (u.h i)
  have hV : V *ᵥ w = 0 := by
    funext i
    have hi := jacobian i
    rw [u.expand, map_sum] at hi
    simpa [V, C, w, Matrix.mulVec, dotProduct, map_mul ρ] using hi
  have hh := congrArg (V.adjugate *ᵥ ·) hV
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  rw [map_sum, Finset.mul_sum, RingHom.map_det]
  apply Finset.sum_eq_zero
  intro i _
  have hv : V.det * ρ (u.h i) = 0 := congrFun hh i
  rw [map_mul ρ, mul_left_comm]
  exact mul_eq_zero_of_right _ hv

theorem transfer (ρ : S →+* T) (P : S)
    (jacobian : ∀ i, ρ (u.δ i u.F) = 0)
    (ker : ∀ a, t.π a = 0 → a ∈ Ideal.span (Set.range u.h))
    (ann : ∀ a, t.π a = 0 ↔ ρ a * ρ P = 0)
    (degree : t.hom s u.C.det) (nested : ρ u.C.det ≠ 0)
    (pair : ∀ a, t.hom s a → ρ a ≠ 0 → ∃ b, t.hom s b ∧ ρ a * ρ b ≠ 0)
    (self : ∀ b, t.hom s b → ∃ c : S, ρ b * ρ P = ρ c * (ρ P * ρ P)) :
    (Matrix.of fun i j ↦ t.π (u.c i j)).det ≠ 0 := by
  intro hzero
  change (t.π.mapMatrix u.C).det = 0 at hzero
  rw [← RingHom.map_det, ann] at hzero
  obtain ⟨b, hb, hn⟩ := pair _ degree nested
  obtain ⟨c, hc⟩ := self b hb
  have hz : t.π (b - c * P) = 0 := by
    rw [ann, map_sub, map_mul ρ, sub_mul, mul_assoc, hc, sub_self]
  have h := u.annihilates ρ jacobian _ (ker _ hz)
  rw [map_sub, map_mul ρ, mul_sub, mul_left_comm _ (ρ c), hzero, mul_zero, sub_zero] at h
  exact hn h

theorem secondJet (p : DegreePart S d t.hom) (ρ : S →+* T) (P : S)
    (one : t.hom 0 1) (dd : 2 ≤ d) (range : d + (d-2) ≤ s)
    (gen : Algebra.adjoin K {a : S | t.hom 1 a} = ⊤)
    (ker : ∀ a, t.π a = 0 → a ∈ Ideal.span (Set.range u.h))
    (hF : t.hom d u.F)
    (syz : ∀ r : ι → S, (∑ j, r j * u.h j) = 0 → ∀ j, t.π (r j) = 0)
    (jacobian : ∀ i, ρ (u.δ i u.F) = 0)
    (ann : ∀ a, t.π a = 0 ↔ ρ a * ρ P = 0)
    (degree : t.hom s u.C.det) (nested : ρ u.C.det ≠ 0)
    (pair : ∀ a, t.hom s a → ρ a ≠ 0 → ∃ b, t.hom s b ∧ ρ a * ρ b ≠ 0)
    (self : ∀ b, t.hom s b → ∃ c : S, ρ b * ρ P = ρ c * (ρ P * ρ P))
    (van : Passes t) :
    ∃ A : Matrix ι ι S, (u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) ∧
      (∀ i j, d < u.e i + u.e j → A i j = 0) ∧
      (∀ i j, t.hom (d - (u.e i + u.e j)) (A i j)) ∧
      IsUnit (A + Aᵀ) :=
  u.recover p one dd range gen ker hF syz
    (u.transfer ρ P jacobian ker ann degree nested pair self) van

end JetInput
end SecondJet
