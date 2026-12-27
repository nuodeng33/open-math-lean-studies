module

public import StructureCompetition.PencilSelection.Square

/-!
# Product marks and exact interpolation

PENCIL-SELECTION.md, opening and §2. Positions refer to actual
products of two monic polynomials of degree twelve. Variation by
an old readout is allowed. Both products are over the same prefix.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def monicTwelve (f : ℝ[X]) : Prop := f.Monic ∧ f.natDegree = 12

def mark (P : Prefix) (F G : ℝ[X]) (t : ℝ) : Prop :=
  ∃ f ∈ P.V, ∃ g ∈ P.V, monicTwelve f ∧ monicTwelve g ∧ F+C t*G-f*g ∈ P.V

def separated (P : Prefix) (F G : ℝ[X]) (R : ℝ) : Prop :=
  ∃ s t : ℝ, s ≠ t ∧ R < |s-t| ∧ mark P F G s ∧ mark P F G t

variable (P : Prefix) {F G : ℝ[X]} {s t R : ℝ}

theorem twelve_input {f : ℝ[X]} (h : f ∈ P.U) :
    P.T+f ∈ P.V ∧ monicTwelve (P.T+f) := by
  have hd : f.natDegree < P.T.natDegree := by
    rw [degree_T]
    exact (bounded_U P _ h).trans_lt (by decide)
  exact ⟨P.V.add_mem (T_mem P) (U_le_V P h),
    (monic_T P).add_of_left (degree_lt_degree hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans (degree_T P)⟩

theorem mark_of_offsets {f g : ℝ[X]} (hf : f ∈ P.U) (hg : g ∈ P.U)
    (he : F+C t*G-(P.T+f)*(P.T+g) ∈ P.V) : mark P F G t :=
  ⟨_,(twelve_input P hf).1,_,(twelve_input P hg).1,
    (twelve_input P hf).2,(twelve_input P hg).2,he⟩

theorem mark_product (h : mark P F G t) : oneProduct P.V (F+C t*G) := by
  obtain ⟨f,hf,g,hg,_,_,he⟩ := h
  exact ⟨f,hf,g,hg,he⟩

theorem plane_left (F G : ℝ[X]) : F ∈ P.plane F G := new_mem _ _
theorem plane_right (F G : ℝ[X]) : G ∈ P.plane F G := old_mem (new_mem _ _)

theorem plane_le {S : Reg} (h : P.V ≤ S) (hf : F ∈ S) (hg : G ∈ S) :
    P.plane F G ≤ S := augment_le (augment_le h hg) hf

theorem mem_plane {f : ℝ[X]} : f ∈ P.plane F G ↔
    ∃ a b : ℝ, ∃ v ∈ P.V, v + C a * F + C b * G = f := by
  constructor
  · intro hf
    obtain ⟨u,hu,a,rfl⟩ := mem_augment.mp hf
    obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hu
    exact ⟨a,b,v,hv,by simp only [smul_eq_C_mul,add_right_comm]⟩
  · rintro ⟨a,b,v,hv,rfl⟩
    exact (P.plane F G).add_mem ((P.plane F G).add_mem (V_le_plane P F G hv)
      (mul_C_mem _ (plane_left _ _ _))) (mul_C_mem _ (plane_right _ _ _))

theorem plane_interpolate (hs : s ≠ t) :
    augment (augment P.V (F+C s*G)) (F+C t*G) = P.plane F G := by
  let V := augment (augment P.V (F+C s*G)) (F+C t*G)
  have hu : F+C s*G ∈ V := old_mem (new_mem _ _)
  have hv : F+C t*G ∈ V := new_mem _ _
  have hg : G ∈ V := by
    have he : C (s-t)⁻¹ * ((F+C s*G) - (F+C t*G)) = G := by
      rw [show F+C s*G-(F+C t*G) = C (s-t)*G by rw [map_sub]; ring,
        ← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hs),map_one,one_mul]
    rw [← he]
    exact mul_C_mem _ (V.sub_mem hu hv)
  have hf : F ∈ V := by
    simpa only [add_sub_cancel_right] using V.sub_mem hu (mul_C_mem s hg)
  have hl (u : ℝ) : F+C u*G ∈ P.plane F G :=
    (P.plane F G).add_mem (plane_left P _ _) (mul_C_mem _ (plane_right P _ _))
  exact le_antisymm (augment_le (augment_le (V_le_plane P F G) (hl _)) (hl _))
    (plane_le P (le_sup_left.trans le_sup_left) hf hg)

theorem program_marks (hs : s ≠ t) (hu : mark P F G s) (hv : mark P F G t) :
    Program P.V 2 (P.plane F G) := by
  rw [← plane_interpolate P hs]
  exact program_extend (program_extend Program.start (mark_product P hu))
    (oneProduct_mono (mark_product P hv) le_sup_left)

theorem program_separated (h : separated P F G R) : Program P.V 2 (P.plane F G) := by
  obtain ⟨_,_,hs,_,hu,hv⟩ := h
  exact program_marks P hs hu hv

theorem mark_old {E : ℝ[X]} (h : mark P F G t) (he : E ∈ P.V) :
    mark P (F+E) G t := by
  obtain ⟨f,hf,g,hg,h₁,h₂,hv⟩ := h
  refine ⟨f,hf,g,hg,h₁,h₂,?_⟩
  rw [show F+E+C t*G-f*g = F+C t*G-f*g+E by ring]
  exact P.V.add_mem hv he

theorem mark_translate (h : mark P F G t) (b : ℝ) :
    mark P (F+C b*G) G (t-b) := by
  obtain ⟨f,hf,g,hg,h₁,h₂,hv⟩ := h
  refine ⟨f,hf,g,hg,h₁,h₂,?_⟩
  rw [show F+C b*G+C (t-b)*G = F+C t*G by rw [map_sub]; ring]
  exact hv

theorem separated_translate (h : separated P F G R) (b : ℝ) :
    separated P (F+C b*G) G R := by
  obtain ⟨s,t,hs,hd,hu,hv⟩ := h
  exact ⟨s-b,t-b,sub_left_inj.ne.mpr hs,by rwa [sub_sub_sub_cancel_right],
    mark_translate P hu b,mark_translate P hv b⟩

end
end StructureCompetition.PencilSelection
