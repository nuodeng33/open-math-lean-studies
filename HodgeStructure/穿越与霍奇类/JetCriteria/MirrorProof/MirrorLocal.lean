import MirrorPole
import Mathlib.Tactic.FieldSimp

namespace Mirror
variable {K I : Type*} [Field K]

/-- Local orders and leading coefficients for nonzero rational functions.
    Constancy records the compactness input. -/
structure Atlas (K I : Type*) [Field K] where
  F : Flow K
  ord : I → K → ℤ
  lc : I → K → K
  nz : ∀ i u, u ≠ 0 → lc i u ≠ 0
  odiv : ∀ i x y, x ≠ 0 → y ≠ 0 → ord i (x/y) = ord i x - ord i y
  opow : ∀ i x (d : ℕ), x ≠ 0 → ord i (x^d) = (d:ℤ)*ord i x
  ldiv : ∀ i x y, x ≠ 0 → y ≠ 0 → lc i (x/y) = lc i x / lc i y
  lpow : ∀ i x (d : ℕ), x ≠ 0 → lc i (x^d) = lc i x ^ d
  constant : ∀ u, u ≠ 0 → (∀ i, ord i u = 0) → F.D u = 0 ∧ ∀ i, lc i u = u
  poles : Finset I
  zeros : Finset I
  offset : I → ℤ
  frame : I → K
  full : poles.Nonempty

namespace Atlas
variable (C : Atlas K I)

/-- The two maps into a parameter line have the same poles as sets.
    The finite test set `zeros` may contain points which do not map to roots. -/
structure MapData (d : ℕ) where
  x : K
  dx : C.F.D x ≠ 0
  good : 1 - x^d ≠ 0
  ram : I → ℕ
  ramPos : ∀ i, ram i ≠ 0
  root : I → ℕ
  rootType : ∀ i ∉ C.poles, root i = 0 ∨ root i = ram i
  disjoint : ∀ i ∈ C.zeros, i ∉ C.poles
  degree : ∑ i ∈ C.zeros, root i = d * ∑ i ∈ C.poles, ram i
  hasPole : ∑ i ∈ C.poles, ram i ≠ 0
  regular : ∀ i ∉ C.poles, C.ord i (1 - x^d) = root i
  localD : ∀ i ∉ C.poles, C.ord i (C.F.D x) = (ram i:ℤ) + C.offset i
  pole : ∀ i ∈ C.poles, C.ord i (1 - x^d) = -(d:ℤ) * (ram i:ℤ)
  poleD : ∀ i ∈ C.poles, C.ord i (C.F.D x) = -(ram i:ℤ) + C.offset i
  lead : ∀ i ∈ C.poles, C.lc i (1 - x^d) = -(C.lc i x)^d
  leadD : ∀ i ∈ C.poles, C.lc i (C.F.D x) = -(ram i:K) * C.lc i x * C.frame i

namespace MapData
variable {C} {d : ℕ} (X Y : C.MapData d)

noncomputable def slope : K := C.F.D X.x / C.F.D Y.x
noncomputable def ratio : K := (1-X.x^d)/(1-Y.x^d) / (X.slope Y)^d

theorem slopeNe : X.slope Y ≠ 0 := div_ne_zero X.dx Y.dx

theorem ratioNe : X.ratio Y ≠ 0 :=
  div_ne_zero (div_ne_zero X.good Y.good) (pow_ne_zero d (X.slopeNe Y))

theorem ord_slope (i : I) :
    C.ord i (X.slope Y) = C.ord i (C.F.D X.x) - C.ord i (C.F.D Y.x) :=
  C.odiv _ _ _ X.dx Y.dx

theorem atPole (i : I) (hi : i ∈ C.poles) :
    C.lc i (X.ratio Y) = ((Y.ram i:K) / X.ram i)^d := by
  have hx := C.nz i _ X.dx
  have hy := C.nz i _ Y.dx
  rw [X.leadD i hi] at hx
  rw [Y.leadD i hi] at hy
  simp only [ne_eq, mul_eq_zero, neg_eq_zero, not_or] at hx hy
  obtain ⟨⟨c,a⟩,hz⟩ := hx
  obtain ⟨⟨e,b⟩,_⟩ := hy
  rw [ratio,C.ldiv _ _ _ (div_ne_zero X.good Y.good) (pow_ne_zero d (X.slopeNe Y)),
      C.ldiv _ _ _ X.good Y.good,C.lpow _ _ _ (X.slopeNe Y),slope,
      C.ldiv _ _ _ X.dx Y.dx,X.lead i hi,Y.lead i hi,X.leadD i hi,Y.leadD i hi,
      neg_div_neg_eq, ← div_pow, ← div_pow]
  congr 1
  field_simp

end MapData
end Atlas
end Mirror
