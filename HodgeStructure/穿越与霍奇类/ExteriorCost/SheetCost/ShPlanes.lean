import ShBezout

noncomputable section
open Finset Classical
namespace Sheet

theorem no_kernel (p r l dim : ℕ) (layer : dim ≤ l+r) (vert : l < 2*p+r) :
    dim + ((2*p+r)-l-1) < 2*(p+r) := by
  omega

theorem pair_cost (p r u : ℕ) : (2*p+r)+u = (p+r)+(p+u) := by
  omega

theorem smooth_graph (p : ℕ) : p < 3*p - 2*p + 1 := by
  omega

theorem fibre_loss (j b a : ℕ) (h : a ≥ j+b) : j < a-b+1 := by
  omega

variable {I : Type} [Fintype I] {A : Type} [AddCommGroup A]

def pushes (z : I → A) : Set A :=
 {v | ∃ c : I → ℤ, v = ∑ i, c i • z i}

theorem detects {z : I → A} {u : A} (h : u ∈ pushes z) (f : A →+ ℤ)
    (hf : f u ≠ 0) : ∃ i, f (z i) ≠ 0 := by
  obtain ⟨c,ec⟩ := h
  by_contra! e
  apply hf
  rw [ec,map_sum]
  exact sum_eq_zero fun i _ => by rw [map_zsmul,e i,zsmul_zero]

variable {B : Type} [AddCommGroup B]

theorem exact_plane (J : Type) [Fintype J] (f : A →+ B)
    (z : I → A) (wanted : J → B)
    (reg : ∀ j, wanted j ∈ pushes (fun i => f (z i)))
    {u : B} (h : u ∈ pushes wanted) :
    u ∈ pushes (fun i => f (z i)) := by
  obtain ⟨t,et⟩ := h
  choose c hc using reg
  refine ⟨fun i => ∑ j, t j * c j i,?_⟩
  rw [et]
  simp only [hc,smul_sum,mul_smul,sum_smul]
  rw [sum_comm]

theorem detect_plane (J : Type) [Fintype J] (f : A →+ B)
    (z : I → A) (wanted : J → B)
    (reg : ∀ j, wanted j ∈ pushes (fun i => f (z i)))
    {u : B} (h : u ∈ pushes wanted)
    (probe : B →+ ℤ) (hu : probe u ≠ 0) :
    ∃ i, probe (f (z i)) ≠ 0 :=
  detects (exact_plane J f z wanted reg h) probe hu

end Sheet
