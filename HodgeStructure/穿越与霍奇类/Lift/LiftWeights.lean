import LiftRational

namespace SharedLift
open Finset
noncomputable section

variable {ι J : Type*}

theorem castMul (f : ℝ →ₗ[ℚ] ℚ) (q : ℚ) (x : ℝ) :
    f (x * (q:ℝ)) = f x * q := by
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Exact rational realization of the same observations with the same support. -/
theorem descendWeights (s : Finset ι) (M : ι → J → ℚ) (b : J → ℚ) (a : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∑ i ∈ s, a i = 1)
    (he : ∀ j, (∑ i ∈ s, a i * (M i j:ℝ)) = (b j:ℝ)) :
    ∃ q : ι → ℚ,
      (∀ i ∈ s, 0 ≤ q i ∧ (0 < q i ↔ 0 < a i)) ∧
      ∑ i ∈ s, q i = 1 ∧ ∀ j, ∑ i ∈ s, q i * M i j = b j := by
  classical
  obtain ⟨f,hf,hq,hp',hn⟩ := finiteRetraction (s.image a)
  refine ⟨fun i => f (a i),?_,?_,?_⟩
  · intro i hi
    have hm := mem_image_of_mem a hi
    refine ⟨hn _ hm (hp i hi),?_,hp' _ hm⟩
    intro h
    by_contra! hl
    have ha := le_antisymm hl (hp i hi)
    change 0 < f (a i) at h
    rw [ha,map_zero] at h
    exact lt_irrefl _ h
  · rw [← map_sum,h1,hf]
  · intro j
    simp_rw [← castMul]
    rw [← map_sum,he,hq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RationalAt (L : J → E →ₗ[ℝ] ℝ) (y : E) : Prop :=
  ∀ j, ∃ q : ℚ, (q:ℝ) = L j y

def Mix (s : Set E) (z : E) : Prop :=
  ∃ t : Finset E, ↑t ⊆ s ∧ ∃ q : E → ℚ,
    (∀ x ∈ t, 0 ≤ q x) ∧ ∑ x ∈ t, q x = 1 ∧ ∑ x ∈ t, (q x:ℝ) • x = z

theorem exactWeights {s : Set E} (hs : s.Finite) (L : J → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hr : ∀ y ∈ s, RationalAt L y) {z : E}
    (hz : RationalAt L z) (h : z ∈ convexHull ℝ s) : Mix s z := by
  classical
  have hm : z ∈ convexHull ℝ (hs.toFinset : Set E) := by simpa using h
  rw [Finset.convexHull_eq] at hm
  obtain ⟨a,hp,h1,he⟩ := hm
  rw [Finset.centerMass_eq_of_sum_1 _ _ h1] at he
  have H (x:E) (j:J) : ∃ q:ℚ, x ∈ hs.toFinset → (q:ℝ) = L j x := by
    by_cases hx : x ∈ s
    · obtain ⟨q,hq⟩ := hr x hx j
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hx (hs.mem_toFinset.mp h)).elim⟩
  choose M hm using H
  choose b hb using hz
  have g (j:J) : ∑ x ∈ hs.toFinset, a x * (M x j : ℝ) = (b j:ℝ) := by
    rw [hb,← he,map_sum]
    apply sum_congr rfl
    intro x hx
    rw [hm _ _ hx, map_smul,smul_eq_mul,id_eq]
  obtain ⟨q,hq,hq1,hqe⟩ := descendWeights hs.toFinset M b a hp h1 g
  refine ⟨hs.toFinset,by simp,q,fun x hx => (hq x hx).1,hq1,?_⟩
  apply sep
  intro j
  rw [map_sum,← hb,← hqe,Rat.cast_sum]
  apply sum_congr rfl
  intro x hx
  rw [map_smul,smul_eq_mul,Rat.cast_mul,hm _ _ hx]

end
end SharedLift
