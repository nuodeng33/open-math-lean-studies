module

public import StructureCompetition.PencilSelection.ComplexPath

/-!
# A complex product modulo the complexified old space

ONE-DIRECTION.md §3. Store a complex polynomial by its real and
imaginary parts. The two old error terms and all four real operand
parts are independent vectors of the full real old space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def complexProduct (V : Reg) (p q : ℝ[X]) : Prop :=
  ∃ f ∈ V, ∃ g ∈ V, ∃ u ∈ V, ∃ v ∈ V,
    p-(f*u-g*v) ∈ V ∧ q-(f*v+g*u) ∈ V

def complexLine (V : Reg) (A G : ℝ[X]) (a b : ℝ) : Prop :=
  complexProduct V (A+C a*G) (C b*G)

variable {P : Prefix} {V : Reg} {A G p q : ℝ[X]} {D : Data} {l : Observers} {a b s : ℝ}

theorem complexLine.real_path (h : complexLine V A G a b) :
    ∃ r : ℝ[X], ∀ x : ℝ, oneProduct V (A+C (a+x*b)*G+C (1+x^2)*r) := by
  obtain ⟨f,hf,g,hg,u,hu,v,hv,h₁,h₂⟩ := h
  refine ⟨g*v,fun x => ⟨_,V.add_mem hf (mul_C_mem x hg),_,V.add_mem hu (mul_C_mem x hv),?_⟩⟩
  convert V.add_mem h₁ (mul_C_mem x h₂) using 1
  rw [map_add,map_mul,map_add,map_one,map_pow]
  ring

theorem Scans.complex (h : Scans P D l) (hc : complexLine D.v A G a b) :
    complexTest (observingGauge P D l) (observe l A) (observe l G) ((a:ℂ)+Complex.I*b) := by
  obtain ⟨r,hr⟩ := hc.real_path
  apply path_complex_test (r := observe l r)
  intro x
  rw [← observe_add,← observe_add]
  exact h.pass (hr x)

theorem complexProduct.of_real (h : oneProduct V p) : complexProduct V p 0 := by
  obtain ⟨f,hf,g,hg,he⟩ := h
  exact ⟨f,hf,0,V.zero_mem,g,hg,0,V.zero_mem,by simpa using he,by simp⟩

theorem complexProduct.scale (h : complexProduct P.V p q) (hs : s ≠ 0) :
    complexProduct (scaledPrefix s P).V (dilate s 24 p) (dilate s 24 q) := by
  obtain ⟨f,hf,g,hg,u,hu,v,hv,h₁,h₂⟩ := h
  have ht := scaled_V hs P (le_refl 12)
  refine ⟨_,ht f hf,_,ht g hg,_,ht u hu,_,ht v hv,?_⟩
  have hx := scaled_V hs P (by decide : 12 ≤ 24) _ h₁
  have hy := scaled_V hs P (by decide : 12 ≤ 24) _ h₂
  rw [dilate_sub,dilate_sub,show 24=12+12 from rfl,dilate_mul,dilate_mul] at hx
  rw [dilate_sub,dilate_add,show 24=12+12 from rfl,dilate_mul,dilate_mul] at hy
  exact ⟨hx,hy⟩

theorem complexProduct.constant (h : complexProduct V p q) (a : ℝ) :
    complexProduct V (C a*p) (C a*q) := by
  obtain ⟨f,hf,g,hg,u,hu,v,hv,h₁,h₂⟩ := h
  refine ⟨_,mul_C_mem a hf,_,mul_C_mem a hg,u,hu,v,hv,?_,?_⟩
  · rw [mul_assoc,mul_assoc,← mul_sub,← mul_sub]
    exact mul_C_mem a h₁
  rw [mul_assoc,mul_assoc,← mul_add,← mul_sub]
  exact mul_C_mem a h₂

end
end StructureCompetition.PencilSelection
