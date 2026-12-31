import NKSwap

namespace NodalKoszul
variable {K R V : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
  [AddCommMonoid V] [Module K V]
variable {E U B Z L : Submodule K R}

theorem high_exchange (incl : U * L ≤ Z) {f : ↥(E * U) →ₗ[K] R →ₗ[K] V}
    (h : Symmetric (E*U) Z f) :
    Symmetric U (E * (U * L)) (block f) := by
  intro u u' x hx
  apply LinearMap.ext
  intro e
  change f (row e u) ((u' : R) * x) = f (row e u') ((u : R) * x)
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro y hy z hz
      exact double_swap incl h e ⟨a,ha⟩ u u' ⟨y,hy⟩ hz
    · intro x y h1 h2; rw [mul_add,mul_add,mul_add,map_add,map_add,h1,h2]
  · intro x y h1 h2; rw [mul_add,mul_add,map_add,map_add,h1,h2]

theorem low_exchange (incl : (E * U) * Z ≤ B)
    {f : ↥(E * U) →ₗ[K] R →ₗ[K] V} (h : Symmetric (E*U) Z f)
    {g : R →ₗ[K] E →ₗ[K] V}
    (hg : ∀ u : U, ∀ v ∈ B, g ((u : R) * v) = block f u v) :
    Symmetric E (U * (U * Z)) g.flip := by
  intro e e' x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro y hy z hz
      let u : U := ⟨a,ha⟩
      let u' : U := ⟨y,hy⟩
      have r1 := hg u ((e' : R) * y * z)
        (incl (Submodule.mul_mem_mul (Submodule.mul_mem_mul e'.2 hy) hz))
      have r2 := hg u' ((e : R) * a * z)
        (incl (Submodule.mul_mem_mul (Submodule.mul_mem_mul e.2 ha) hz))
      change g ((e' : R) * (a * (y * z))) e = g ((e : R) * (a * (y * z))) e'
      rw [show (e' : R) * (a * (y * z)) = (u : R) * ((e' : R) * y * z)
            by change _ = a * _; ac_rfl, r1,
          show (e : R) * (a * (y * z)) = (u' : R) * ((e : R) * a * z)
            by change _ = y * _; ac_rfl, r2]
      exact h (row e u) (row e' u') z hz
    · intro x y h1 h2; rw [mul_add,mul_add,mul_add,map_add,map_add,h1,h2]
  · intro x y h1 h2; rw [mul_add,mul_add,map_add,map_add,h1,h2]

theorem transfer (inside : U * L ≤ Z) (dom : (E * U) * Z ≤ B)
    (high : Descends U B (E * (U * L)) (E →ₗ[K] V))
    (low : Descends E (U * B) (U * (U * Z)) V) :
    Descends (E * U) B Z V := by
  intro f hf
  obtain ⟨g,hg⟩ := high (block f) (high_exchange inside hf)
  obtain ⟨l,hl⟩ := low g.flip (low_exchange dom hf hg)
  refine ⟨l,?_⟩
  rintro ⟨x,hx⟩ v hv
  change l (x * v) = f ⟨x,hx⟩ v
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    let e : E := ⟨a,ha⟩
    let u : U := ⟨b,hb⟩
    rw [mul_assoc]
    exact (hl e (b*v) (Submodule.mul_mem_mul hb hv)).trans
      (congrArg (fun s : E →ₗ[K] V ↦ s e) (hg u v hv))
  | add x hx y hy ihx ihy =>
    rw [add_mul,map_add,ihx,ihy]
    exact (congrArg (fun s : R →ₗ[K] V ↦ s v)
      (map_add f ⟨x,hx⟩ ⟨y,hy⟩)).symm

end NodalKoszul