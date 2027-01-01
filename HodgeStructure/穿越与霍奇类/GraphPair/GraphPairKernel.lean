import GraphPairDifference

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem range_eq {a : ℚ} (ha : a ≠ 0) :
    ∀ p : V × V, p ∈ LinearMap.range (gap (V := V) a) ↔ p.1 = 0 := by
  intro p
  constructor
  · rintro ⟨x,rfl⟩
    rw [gap_eq]
  intro h
  have ne : (2*a) ≠ 0 := mul_ne_zero two_ne_zero ha
  refine ⟨((2*a)⁻¹ • p.2,0),?_⟩
  rw [gap_eq,smul_inv_smul₀ ne]
  exact Prod.ext h.symm rfl

theorem gap_rank {a : ℚ} (ha : a ≠ 0) :
    Module.finrank ℚ (LinearMap.range (gap (V := V) a)) = Module.finrank ℚ V := by
  let f := (LinearMap.snd ℚ V V).comp (LinearMap.range (gap a)).subtype
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      have hx := (range_eq ha x.val).mp x.property
      have hy := (range_eq ha y.val).mp y.property
      exact Subtype.ext (Prod.ext (hx.trans hy.symm) h)
    intro v
    exact ⟨⟨(0,v),(range_eq ha _).mpr rfl⟩,rfl⟩
  exact (LinearEquiv.ofBijective f hb).finrank_eq

end GraphPair
