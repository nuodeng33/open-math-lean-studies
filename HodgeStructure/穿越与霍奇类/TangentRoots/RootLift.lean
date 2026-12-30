import RootTrace
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.Ring

namespace TangentRoots

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

variable {b : Form V ℤ} {s : Form V A}

def Sat (U : Submodule ℤ A) : Submodule ℤ A where
  carrier := {x | ∃ k : ℤ, k % 2 = 1 ∧ k • x ∈ U}
  zero_mem' := ⟨1,by decide,by rw [smul_zero]; exact U.zero_mem⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,by rw [Int.mul_emod,ha,hb];decide,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm a b x]
    exact U.add_mem (U.smul_mem b hx) (U.smul_mem a hy)
  smul_mem' := by
    rintro a x ⟨k,hk,hx⟩
    exact ⟨k,hk,by rw [smul_comm]; exact U.smul_mem _ hx⟩

theorem in_sat {U : Submodule ℤ A} {x : A} (h : x ∈ U) : x ∈ Sat U :=
  ⟨1,by decide,by rw [one_smul];exact h⟩

theorem clear_quotient (U : Submodule ℤ A) : ClearOdd (A ⧸ Sat U) := by
  intro a y ha hy
  obtain ⟨x,rfl⟩ := (Sat U).mkQ_surjective y
  rw [← map_smul] at hy
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy ⊢
  obtain ⟨k,hk,hx⟩ := hy
  exact ⟨k*a,by rw [Int.mul_emod,hk,ha];decide,by rw [mul_smul];exact hx⟩

/-- Geometric realization is represented by a submodule of the target. -/
structure Supported (b : Form V ℤ) (s : Form V A) (U : Submodule ℤ A) : Prop where
  form : Symmetric b
  symbol : Symmetric s
  odd_pair : ∃ x, Active b x
  positive : ∃ w, b w w = 2 ∧ (5 : ℤ) • s w w ∈ U
  negative : ∀ x, Active b x → ∃ u,
    let d := x + (2 : ℤ) • u
    b d d = -2 ∧
    (∃ z, b d z = 0 ∧ 0 < b z z) ∧
    (∀ y, b d y = 0 → 0 < b y y → (3 : ℤ) • s d y ∈ U)

variable {U : Submodule ℤ A}

theorem Supported.negative_input (h : Supported b s U) :
    NegativeInput b (s.compr₂ (Sat U).mkQ) := by
  intro x hx
  obtain ⟨u,hs,hp,hn⟩ := h.negative x hx
  refine ⟨u,hs,hp,?_⟩
  intro y hy hpos
  change (3 : ℤ) • (Sat U).mkQ _ = 0
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact in_sat (hn y hy hpos)

theorem Supported.positive_input (h : Supported b s U) :
    PositiveInput b (s.compr₂ (Sat U).mkQ) := by
  obtain ⟨w,hw,hw'⟩ := h.positive
  refine ⟨w,hw,?_⟩
  change (5 : ℤ) • (Sat U).mkQ _ = 0
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact in_sat hw'

theorem evaluate_map {G : Type*} [AddCommGroup G] (f : A →ₗ[ℤ] G)
    (L : List (ℤ × V × V)) : f (evaluate s L) = evaluate (s.compr₂ f) L := by
  induction L with
  | nil => rw [evaluate,evaluate,map_zero]
  | cons q L ih =>
    obtain ⟨k,x,y⟩ := q
    rw [evaluate,evaluate,map_add,map_smul,ih]
    rfl

theorem Supported.odd_multiple [Module.Finite ℤ V] (h : Supported b s U)
    (L : List (ℤ × V × V)) (ht : 2 ∣ evaluate b L) :
    ∃ k : ℤ, k % 2 = 1 ∧ k • evaluate s L ∈ U := by
  have hs : Symmetric (s.compr₂ (Sat U).mkQ) := by
    intro x y
    exact congrArg (Sat U).mkQ (h.symbol x y)
  have h₁ := kill_even (clear_quotient U) h.form hs h.negative_input h.positive_input
    h.odd_pair L ht
  rw [← evaluate_map,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h₁
  exact h₁

def table (u H f : V) (z t : ℤ) (L : List (ℤ × V × V)) :=
  (z,u,u) :: (1,u,H) :: (t,u,f) :: L

/-- Congruence from the six-degree index test, before multiplying by 10.
The period is 2a, and the last coefficient corrects the trace. -/
theorem trace_lift (u H f : V) (z a c : ℤ) (L : List (ℤ × V × V))
    (huf : b u f = -(2*a))
    (hc : 2*a ∣ z * b u u + b u H + evaluate b L + 10*c) :
    ∃ t : ℤ, evaluate b (table u H f z t L) = -10 * (c + a^2*z) := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k + 5*a*z,?_⟩
  simp only [table,evaluate,zsmul_eq_mul,Int.cast_id,huf]
  calc
    _ = z*b u u + b u H + evaluate b L + 10*c - 2*a*k - 10*(c+a^2*z) := by ring
    _ = _ := by rw [hk]; ring

theorem Supported.realize [Module.Finite ℤ V] (h : Supported b s U)
    (u H f : V) (z a c : ℤ) (L : List (ℤ × V × V))
    (huf : b u f = -(2*a))
    (hc : 2*a ∣ z * b u u + b u H + evaluate b L + 10*c) :
    ∃ t k : ℤ, evaluate b (table u H f z t L) = -10 * (c + a^2*z)
      ∧ k % 2 = 1 ∧ k • evaluate s (table u H f z t L) ∈ U := by
  obtain ⟨t,ht⟩ := trace_lift u H f z a c L huf hc
  obtain ⟨k,hk,hs⟩ := h.odd_multiple _ <| show 2 ∣ evaluate b (table u H f z t L) by
    rw [ht]
    exact dvd_mul_of_dvd_left (by decide) _
  exact ⟨t,k,ht,hk,hs⟩

end TangentRoots
