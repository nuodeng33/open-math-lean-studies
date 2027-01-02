import OrbitCoSide

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

def above (p : V →ₗ[K] K) (e : V) (L : Submodule K (Operators K V)) :
    Submodule K (V →ₗ[K] K) where
  carrier := {q | upper p e q ∈ L}
  zero_mem' := by
    change upper p e 0 ∈ L
    simp [upper]
  add_mem' := by
    intro x y hx hy
    have h : upper p e (x+y) = upper p e x + upper p e y := by
      ext z
      simp [upper]
      module
    change upper p e (x+y) ∈ L
    rw [h]
    exact L.add_mem hx hy
  smul_mem' := by
    intro c x hx
    have h : upper p e (c • x) = c • upper p e x := by
      ext z
      simp [upper]
      module
    change upper p e (c • x) ∈ L
    rw [h]
    exact L.smul_mem c hx

variable {a : K} [CharZero K] [FiniteDimensional K V]

theorem allUpper (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (br : brackets L) (irr : acts L) (q : V →ₗ[K] K) : upper p e q ∈ L := by
  let B := above p e L
  have hit : ∀ z ≠ (0:V), ∃ f ∈ (B : Set (V →ₗ[K] K)), f z ≠ 0 := by
    intro z hz
    by_contra! h
    have hp' : p ∈ B := by
      change upper p e p ∈ L
      simp [upper, hp]
    have hz' : z ∈ below p L := by
      refine ⟨h p hp', ?_⟩
      intro A hA
      exact h (p.comp A) (block hp neq norm A hA).2
    rw [noBelow hp neq norm br irr] at hz'
    exact hz hz'
  have hv := Submodule.span_eq_top_of_ne_zero hit
  rw [Submodule.span_eq] at hv
  change q ∈ B
  rw [hv]
  exact Submodule.mem_top

theorem matrixUnit (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (br : brackets L) (irr : acts L) (x : V) (q : V →ₗ[K] K) :
    q.smulRight x - q x • p.smulRight e ∈ L := by
  have hl := allLower hp neq norm br irr x
  have hr := allUpper hp neq norm br irr q
  have eq : q.smulRight x - q x • p.smulRight e =
      (lower p e x * upper p e q - upper p e q * lower p e x)
        + q e • lower p e x + p x • upper p e q := by
    ext z
    simp [lower, upper, hp]
    module
  rw [eq]
  exact L.add_mem (L.add_mem (br _ hl _ hr) (L.smul_mem _ hl)) (L.smul_mem _ hr)

end OrbitCo