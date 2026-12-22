module

public import StructureCompetition.PencilSelection.Simultaneous

/-!
# From the two crossing problems to all projective directions

PENCIL-SELECTION.md (1) and §2. The size parameter may depend on
the direction. The error and the position separation are both in
the original polynomial coordinates.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable (P : Prefix) {A F G : ℝ[X]}

def keepsUpper (A G : ℝ[X]) : Prop :=
  ∀ τ R : ℝ, ∃ e ∈ P.D, separated P (A+C τ*G) (G+e) R

def keepsLower (A G : ℝ[X]) : Prop :=
  ∀ R : ℝ, ∃ e ∈ P.D, separated P (A+e) G R

def selects (F G : ℝ[X]) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∀ R : ℝ,
    ∃ d ∈ P.D, ∃ e ∈ P.D, C a*d + C b*e = 0 ∧ separated P (F+d) (G+e) R

theorem separated_old {u : ℝ[X]} {R : ℝ} (h : separated P F G R) (hu : u ∈ P.V) :
    separated P (F+u) G R := by
  obtain ⟨s,t,hs,hd,h₁,h₂⟩ := h
  exact ⟨s,t,hs,hd,mark_old P h₁ hu,mark_old P h₂ hu⟩

theorem restore_directions (hu : keepsUpper P A G) (hl : keepsLower P A G)
    {v : ℝ[X]} (hv : v ∈ P.V) (b₀ : ℝ) :
    selects P (A+C b₀*G+v) G := by
  intro a b _ R
  by_cases ha : a = 0
  · obtain ⟨d,hd,h⟩ := hl R
    refine ⟨d,hd,0,P.D.zero_mem,by simp [ha],?_⟩
    rw [add_zero,show A+C b₀*G+v+d = A+d+C b₀*G+v by ring]
    exact separated_old P (separated_translate P h b₀) hv
  obtain ⟨e,he,h⟩ := hu (b₀+b/a) R
  refine ⟨C (-(b/a))*e,mul_C_mem _ he,e,he,?_,?_⟩
  · rw [← mul_assoc,← map_mul,show a * -(b/a) = -b by field_simp,map_neg,neg_mul,
      neg_add_cancel]
  rw [show A+C b₀*G+v+C (-(b/a))*e =
      A+C (b₀+b/a)*G+C (-(b/a))*(G+e)+v by rw [map_add,map_neg]; ring]
  exact separated_old P (separated_translate P h (-(b/a))) hv

theorem keepsLower_of_selects (h : selects P F G) : keepsLower P F G := by
  intro R
  obtain ⟨d,hd,e,_,hz,he⟩ := h 0 1 (Or.inr one_ne_zero) R
  simp only [map_zero,map_one,zero_mul,zero_add,one_mul] at hz
  rw [hz,add_zero] at he
  exact ⟨d,hd,he⟩

theorem selected_high (h : selects P F G) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (R : ℝ) :
    ∃ F₁ G₁, C a*F₁+C b*G₁ = C a*F+C b*G ∧
      (∀ n : ℕ, 7 ≤ n → F₁.coeff n = F.coeff n ∧ G₁.coeff n = G.coeff n) ∧
      separated P F₁ G₁ R ∧ Program P.V 2 (P.plane F₁ G₁) := by
  obtain ⟨d,hd,e,he,hz,hs⟩ := h a b hab R
  refine ⟨F+d,G+e,?_,fun n hn => ⟨high_preserved P hd F hn,high_preserved P he G hn⟩,
    hs,program_separated P hs⟩
  rw [mul_add,mul_add,add_add_add_comm,hz,add_zero]

theorem selected_six (h : selects P F G) {p : ℝ[X]} (hp : p ∈ P.plane F G) (R : ℝ) :
    ∃ F₁ G₁, separated P F₁ G₁ R ∧ Program initial 6 (P.plane F₁ G₁) ∧
      P.V ≤ P.plane F₁ G₁ ∧ p ∈ P.plane F₁ G₁ := by
  obtain ⟨a,b,v,hv,rfl⟩ := (mem_plane P).mp hp
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · obtain ⟨F₁,G₁,he,_,hs,hg⟩ := selected_high P h a b hab R
    refine ⟨_,_,hs,compose_program (program_V P) hg,V_le_plane _ _ _,?_⟩
    exact (mem_plane P).mpr ⟨a,b,v,hv,by rw [add_assoc,he,add_assoc]⟩
  push Not at hab
  obtain ⟨d,_,hs⟩ := keepsLower_of_selects P h R
  refine ⟨_,_,hs,compose_program (program_V P) (program_separated P hs),
    V_le_plane _ _ _,?_⟩
  simpa only [hab.1,hab.2,map_zero,zero_mul,add_zero] using V_le_plane P (F+d) G hv

theorem lower_supplies_seven (h : keepsLower P F G) :
    ∃ S, Program initial 7 S ∧ P.plane F G ≤ S := by
  obtain ⟨d,hd,s,t,hst,_,ha,hb⟩ := h 0
  have hx : F-(F+d) ∈ P.D := by simpa using P.D.neg_mem hd
  obtain ⟨S,hS,hg⟩ := corrected_plane P hst ha hb
    (oneProduct_mono (low_product P hx) (early_le_V P))
  exact ⟨S,compose_program (program_V P) hS,hg⟩

/-- PARALLEL-REPAIR.md part 3. An exact statement about the output
with a three-coordinate low correction, not an approximation claim. -/
theorem lower_product_output (h : keepsLower P F G) (hg : G.natDegree ≤ 20)
    {v : ℝ[X]} (hv : v ∈ P.V) (R : ℝ) :
    ∃ d ∈ P.D, separated P (F+d) G R ∧
      (∃ S, Program initial 7 S ∧ F*G+v+d*G ∈ S) ∧
      ∀ n : ℕ, 27 ≤ n → (F*G+v+d*G).coeff n = (F*G+v).coeff n := by
  obtain ⟨d,hd,hs⟩ := h R
  have he : F*G+v+d*G = (F+d)*G+v := by ring
  refine ⟨d,hd,hs,?_,fun n hn => by rw [he]; exact high_product P hd hg F v hn⟩
  have hp := compose_program (program_V P) (program_separated P hs)
  refine ⟨_,hp.gate (plane_left P _ _) (plane_right P _ _),?_⟩
  rw [he]
  exact Submodule.add_mem _ (new_mem _ _) (old_mem (V_le_plane P _ _ hv))

end
end StructureCompetition.PencilSelection
