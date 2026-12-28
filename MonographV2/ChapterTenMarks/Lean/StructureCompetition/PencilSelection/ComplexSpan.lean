module

public import StructureCompetition.PencilSelection.ComplexUnique

/-!
# The actual complex polynomial span of the old registers

ONE-DIRECTION.md §3. Identify the split-coordinate definition with
arbitrary factors and an arbitrary old readout in the complex span
of the real old space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def complexify (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

def joinParts (p q : ℝ[X]) := complexify p+C Complex.I*complexify q

def complexSpan (V : Reg) := Submodule.span ℂ (complexify '' (V : Set ℝ[X]))

def overComplex (V : Reg) (p : ℂ[X]) :=
  ∃ x ∈ complexSpan V, ∃ y ∈ complexSpan V, p-x*y ∈ complexSpan V

variable {V : Reg} {p q f g : ℝ[X]} {x : ℂ[X]}

theorem joinParts_inj (h : joinParts p q = joinParts f g) : p=f ∧ q=g := by
  have he (i : ℕ) := congrArg (fun u : ℂ[X] => u.coeff i) h
  simp only [joinParts,complexify,coeff_add,coeff_C_mul,coeff_map,Complex.ofRealHom_eq_coe] at he
  constructor
  · ext i
    simpa using congrArg Complex.re (he i)
  ext i
  simpa using congrArg Complex.im (he i)

theorem joinParts_mul (p q f g : ℝ[X]) :
    joinParts p q*joinParts f g = joinParts (p*f-q*g) (p*g+q*f) := by
  have hi : (C Complex.I:ℂ[X])^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp only [joinParts,complexify,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul]
  linear_combination (q.map Complex.ofRealHom*g.map Complex.ofRealHom)*hi

theorem joinParts_scale (p q : ℝ[X]) (a : ℂ) :
    a • joinParts p q = joinParts (C a.re*p-C a.im*q) (C a.re*q+C a.im*p) := by
  have ha : joinParts (C a.re) (C a.im) = C a := by
    simp only [joinParts,complexify,Polynomial.map_C,Complex.ofRealHom_eq_coe,← map_mul,
      ← map_add,mul_comm Complex.I,Complex.re_add_im]
  rw [smul_eq_C_mul,← ha,joinParts_mul]

theorem complexSpan_parts (h : x ∈ complexSpan V) : ∃ p ∈ V, ∃ q ∈ V, x = joinParts p q := by
  unfold complexSpan at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨p,hp,0,V.zero_mem,by simp [joinParts,complexify]⟩
  | zero => exact ⟨0,V.zero_mem,0,V.zero_mem,by simp [joinParts,complexify]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,q,hq,rfl⟩ := hx
    obtain ⟨f,hf,g,hg,rfl⟩ := hy
    exact ⟨_,V.add_mem hp hf,_,V.add_mem hq hg,by
      simp only [joinParts,complexify,Polynomial.map_add];ring⟩
  | smul a x _ hx =>
    obtain ⟨p,hp,q,hq,rfl⟩ := hx
    exact ⟨_,V.sub_mem (mul_C_mem a.re hp) (mul_C_mem a.im hq),
      _,V.add_mem (mul_C_mem a.re hq) (mul_C_mem a.im hp),joinParts_scale ..⟩

theorem joinParts_mem : joinParts p q ∈ complexSpan V ↔ p ∈ V ∧ q ∈ V := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := complexSpan_parts h
    obtain ⟨rfl,rfl⟩ := joinParts_inj he
    exact ⟨hu,hv⟩
  rintro ⟨hp,hq⟩
  have hu : complexify p ∈ complexSpan V := subset_span (Set.mem_image_of_mem _ hp)
  have hv : complexify q ∈ complexSpan V := subset_span (Set.mem_image_of_mem _ hq)
  rw [joinParts,← smul_eq_C_mul]
  exact (complexSpan V).add_mem hu ((complexSpan V).smul_mem _ hv)

end
end StructureCompetition.PencilSelection
