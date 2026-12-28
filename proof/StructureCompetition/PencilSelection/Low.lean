module

public import StructureCompetition.PencilSelection.Prefix

/-!
# One genuine product for the three low coordinates

PENCIL-SELECTION.md (1) and §4, PARALLEL-REPAIR.md §3.
The correcting product uses only the first two gates. No coefficient
above degree six changes in the prescribed readout.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

/-- Real multiplication, up to one free old readout. -/
def oneProduct (V : Reg) (p : ℝ[X]) : Prop := ∃ f ∈ V, ∃ g ∈ V, p - f*g ∈ V

theorem oneProduct_mono {U V : Reg} {p : ℝ[X]} (h : oneProduct U p) (hs : U ≤ V) :
    oneProduct V p := by
  obtain ⟨f,hf,g,hg,he⟩ := h
  exact ⟨f,hs hf,g,hs hg,hs he⟩

theorem program_extend {U V : Reg} {m : ℕ} {p : ℝ[X]} (g : Program U m V)
    (h : oneProduct V p) : Program U (m+1) (augment V p) := by
  obtain ⟨f,hf,q,hq,he⟩ := h
  rw [augment_eq he]
  exact g.gate hf hq

abbrev Prefix.D (P : Prefix) : Reg :=
  augment (augment (ℝ ∙ (P.L * X^2)) (P.L * X)) (X^3)

def Prefix.low (P : Prefix) (c d e : ℝ) : ℝ[X] :=
  C c * (P.L * X^2) + C d * (P.L * X) + C e * X^3

variable (P : Prefix)

theorem low_mem (c d e : ℝ) : P.low c d e ∈ P.D := by
  exact P.D.add_mem (P.D.add_mem
    (mul_C_mem c (old_mem (old_mem (mem_span_singleton_self _))))
    (mul_C_mem d (old_mem (new_mem _ _)))) (mul_C_mem e (new_mem _ _))

theorem low_iff {p : ℝ[X]} : p ∈ P.D ↔ ∃ c d e, P.low c d e = p := by
  constructor
  · intro hp
    obtain ⟨u,hu,e,rfl⟩ := mem_augment.mp hp
    obtain ⟨v,hv,d,rfl⟩ := mem_augment.mp hu
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    exact ⟨c,d,e,by simp only [Prefix.low,smul_eq_C_mul]⟩
  · rintro ⟨c,d,e,rfl⟩
    exact low_mem P c d e

theorem low_bounded : bounded P.D 6 := by
  intro p hp
  obtain ⟨c,d,e,rfl⟩ := (low_iff P).mp hp
  unfold Prefix.low Prefix.L quartic
  compute_degree!

theorem high_preserved {p : ℝ[X]} (h : p ∈ P.D) (f : ℝ[X]) {n : ℕ} (hn : 7 ≤ n) :
    (f + p).coeff n = f.coeff n := by
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((low_bounded P p h).trans_lt hn),add_zero]

theorem low_product {p : ℝ[X]} (h : p ∈ P.D) : oneProduct early p := by
  obtain ⟨c,d,e,rfl⟩ := (low_iff P).mp h
  by_cases hcd : c = 0 ∧ d = 0
  · obtain ⟨rfl,rfl⟩ := hcd
    refine ⟨C e * X^2,mul_C_mem e early_X2,X,early_X,?_⟩
    simp only [Prefix.low,map_zero,zero_mul,zero_add]
    rw [show C e * X^3 - C e * X^2 * X = (0 : ℝ[X]) by ring]
    exact early.zero_mem
  have hab : ∃ a b : ℝ, e = a*d+b*c := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd => hcd ⟨hc,hd⟩
      exact ⟨e/d,0,by rw [div_mul_cancel₀ _ hd,zero_mul,add_zero]⟩
    exact ⟨0,e/c,by rw [div_mul_cancel₀ _ hc,zero_mul,zero_add]⟩
  obtain ⟨a,b,rfl⟩ := hab
  refine ⟨P.L + C a * X^2 + C b * X,
    early.add_mem (early.add_mem (L_mem P) (mul_C_mem a early_X2)) (mul_C_mem b early_X),
    C c * X^2 + C d * X,early.add_mem (mul_C_mem _ early_X2) (mul_C_mem _ early_X),?_⟩
  have he : P.low c d (a*d+b*c) -
      (P.L + C a * X^2 + C b * X) * (C c * X^2 + C d * X) =
      -(C (a*c) * X^4 + C (b*d) * X^2) := by
    simp only [Prefix.low,map_add,map_mul]
    ring
  rw [he]
  exact early.neg_mem (early.add_mem (mul_C_mem _ early_X4) (mul_C_mem _ early_X2))

/-- Consequence for the product of the corrected factors, with the
lower factor unchanged. This only controls coefficients 27 and up. -/
theorem high_product {p G : ℝ[X]} (h : p ∈ P.D) (hg : G.natDegree ≤ 20)
    (F r : ℝ[X]) {n : ℕ} (hn : 27 ≤ n) :
    ((F+p)*G+r).coeff n = (F*G+r).coeff n := by
  have hb : (p*G).natDegree ≤ 26 :=
    natDegree_mul_le.trans (Nat.add_le_add (low_bounded P _ h) hg)
  rw [add_mul,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (hb.trans_lt hn),
    add_zero,coeff_add]

end
end StructureCompetition.PencilSelection
