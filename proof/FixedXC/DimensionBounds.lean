module

public import FixedXC.Generic
public import FixedXC.Growth

/-! Generic lower examples and sublinear worst-case upper bounds. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open Filter Asymptotics

variable {d n m : ℕ}

/-- Counting all vertex coordinates in the homogeneous slack space yields the
square-root lower bound in arbitrary dimension. -/
theorem generic_lower (p : Fin n → Point d)
    (hv : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hi : AlgebraicIndependent ℚ (fun a : Fin n × Fin d ↦ p a.1 a.2))
    (h : HasExtendedFormulation (convexHull ℝ (Set.range p)) m) :
    4 * (d * n) ≤ (m + d + 1) ^ 2 := by
  obtain ⟨k, g, hk, hmem⟩ := Lower.vertex_field (convex_convexHull ℝ _) h
  let K := IntermediateField.adjoin ℚ (Set.range g)
  let e := (Fintype.equivFin (Fin n × Fin d)).symm
  have hbound : Fintype.card (Fin n × Fin d) ≤ Fintype.card (Fin k) := by
    apply PolygonXC.Lower.card_le_generators (hi.comp e e.injective) g
    intro i
    exact isAlgebraic_algebraMap (A := ℝ) (⟨_, hmem _ (hv (e i).1) (e i).2⟩ : K)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm n d] at hbound
  exact (Nat.mul_le_mul_left 4 hbound).trans hk

/-- For every admissible pair of dimension and vertex count the lower witness
is full-dimensional and has exactly the indicated number of vertices. -/
theorem full_dimensional_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    ∃ p : Fin n → Point d, Function.Injective p ∧
      affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      4 * (d * n) ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + d + 1) ^ 2 := by
  obtain ⟨p, hp, hF, hV, hi, _⟩ := Lower.generic_vertices hd hn
  refine ⟨p, hp, hF, hV, generic_lower p ?_ hi (minimal_formulation (by omega) p)⟩
  intro i
  rw [hV]
  exact Set.mem_range_self i

theorem worst_lower (hd : 2 ≤ d) (hn : d+1 ≤ n) :
    2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n := by
  obtain ⟨p, _, _, _, h⟩ := full_dimensional_lower hd hn
  have hu := hull_le_worst (show 0 < n by omega) p
  have hbound := h.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_right hu d) 1) 2)
  have hc : 4 * ((d : ℝ) * n) ≤ ((worst d n : ℝ) + d + 1) ^ 2 := by
    exact_mod_cast hbound
  have hs := (Real.sqrt_le_iff.mpr ⟨by positivity, hc⟩)
  have he : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), he] at hs
  linarith

theorem Economy.worst_bounds (h : Economy (d+1)) (hd : 2 ≤ d) :
    (∀ n : ℕ, d+1 ≤ n → 2 * Real.sqrt ((d : ℝ) * n) - d - 1 ≤ worst d n) ∧
    (fun n ↦ (worst d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) :=
  ⟨fun _ hn ↦ worst_lower hd hn, h.worst_littleO⟩

end FixedXC
