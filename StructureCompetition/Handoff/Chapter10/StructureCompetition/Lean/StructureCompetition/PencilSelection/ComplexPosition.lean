module

public import StructureCompetition.PencilSelection.ComplexSpan

/-!
# The sole product line over the complex numbers

ONE-DIRECTION.md §§2–3. The pencil coordinate is taken relative to
A. Neither a second complex finite position nor the direction at
infinity can be represented, even with arbitrary complex operands.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {p q : ℝ[X]} {Y : ℝ[X]} {d : ℝ}

theorem joinParts_sub (p q u v : ℝ[X]) :
    joinParts p q-joinParts u v=joinParts (p-u) (q-v) := by
  simp only [joinParts,complexify,Polynomial.map_sub]
  ring

theorem overComplex_iff : overComplex V (joinParts p q) ↔ complexProduct V p q := by
  constructor
  · rintro ⟨f,hf,g,hg,he⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := complexSpan_parts hf
    obtain ⟨c,hc,d,hd,rfl⟩ := complexSpan_parts hg
    rw [joinParts_mul,joinParts_sub,joinParts_mem] at he
    exact ⟨a,ha,b,hb,c,hc,d,hd,he⟩
  rintro ⟨a,ha,b,hb,c,hc,d,hd,he⟩
  refine ⟨_,joinParts_mem.mpr ⟨ha,hb⟩,_,joinParts_mem.mpr ⟨hc,hd⟩,?_⟩
  rw [joinParts_mul,joinParts_sub,joinParts_mem]
  exact he

theorem joinParts_line (A G : ℝ[X]) (z : ℂ) :
    complexify A+C z*complexify G = joinParts (A+C z.re*G) (C z.im*G) := by
  have he : (C z:ℂ[X]) = C (z.re:ℂ)+C Complex.I*C (z.im:ℂ) := by
    rw [← map_mul,← map_add,mul_comm Complex.I,Complex.re_add_im]
  simp only [joinParts,complexify,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Complex.ofRealHom_eq_coe,he]
  ring

theorem overComplex_real : overComplex V (complexify p) ↔ complexProduct V p 0 := by
  simpa only [joinParts,complexify,Polynomial.map_zero,mul_zero,add_zero] using
    (overComplex_iff (V := V) (p := p) (q := 0))

theorem TailData.complex_only (h : TailData Y d) :
    (∀ z : ℂ, overComplex (chosenPrefix Y d).V
      (complexify (chosenHead Y d)+C z*complexify (chosenSecond Y d)) ↔ z=0) ∧
      ¬ overComplex (chosenPrefix Y d).V (complexify (chosenSecond Y d)) := by
  refine ⟨fun z => ⟨?_,?_⟩,fun he => h.complex_lower (overComplex_real.mp he)⟩
  · rw [joinParts_line,overComplex_iff]
    intro hc
    obtain ⟨hx,hy⟩ := h.complex_head hc
    exact Complex.ext hx hy
  rintro rfl
  rw [map_zero,zero_mul,add_zero,overComplex_real]
  have hs := (seed_isolated ⟨_,Metric.ball_subset_closedBall h.box⟩).head
  exact complexProduct.of_real (hs.scale (tailScale_pos h.negative).ne')

end
end StructureCompetition.PencilSelection
