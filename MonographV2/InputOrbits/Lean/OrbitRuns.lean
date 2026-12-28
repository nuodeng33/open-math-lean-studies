import OrbitSpaces
import AffinePrefixProgramInverse

/-! Affine changes of the inputs transport every intermediate space. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def line (V : Reg) (j : ℕ) (p : ℝ[X]) := ∃ U, Program V j U ∧ p ∈ U
def reach (V : Reg) (j : ℕ) (Y : ℝ[X]) :=
  ∃ p, line V j p ∧ ∃ a b : ℝ, a ≠ 0 ∧ p.comp (C a * X + C b) = Y
def attainable (V : Reg) (j r : ℕ) : Set (VectorAt r) :=
  {v | ∃ p : ℝ[X], p.natDegree = r ∧ p ≠ 0 ∧ reach V j p ∧ vector r p = v}

variable {V : Reg} {j r : ℕ} {p : ℝ[X]}

lemma line_zero : line V 0 p ↔ p ∈ V := by
  constructor
  · rintro ⟨U,h,hp⟩
    cases h
    exact hp
  exact fun h => ⟨V,Program.start,h⟩

lemma line.pad (h : line V j p) {n : ℕ} (le : j ≤ n) : line V n p := by
  obtain ⟨U,hU,hp⟩ := h
  refine ⟨U,?_,hp⟩
  induction le with
  | refl => exact hU
  | step _ ih => exact program_pad ih

lemma line.smulC (a : ℝ) (h : line V j p) : line V j (C a * p) := by
  obtain ⟨U,hU,hp⟩ := h
  exact ⟨U,hU,mul_C_mem _ hp⟩

lemma line.toReach (h : line V j p) : reach V j p :=
  ⟨p,h,1,0,one_ne_zero,by simp⟩

lemma line.one {f g c : ℝ[X]} (hf : f ∈ V) (hg : g ∈ V) (hc : c ∈ V) :
    line V 1 (f*g+c) :=
  ⟨_,Program.start.gate hf hg,(augment V _).add_mem (new_mem _ _) (old_mem hc)⟩

lemma line.two {f g b n c : ℝ[X]} (hf : f ∈ V) (hg : g ∈ V)
    (hb : b ∈ V) (hn : n ∈ V) (hc : c ∈ V) :
    line V 2 ((f*g+b+n)*(f*g+b-n)+c) := by
  let W := augment V (f*g)
  have hw : f*g+b ∈ W := W.add_mem (new_mem _ _) (old_mem hb)
  exact ⟨_,(Program.start.gate hf hg).gate (W.add_mem hw (old_mem hn)) (W.sub_mem hw (old_mem hn)),
    (augment W _).add_mem (new_mem _ _) (old_mem (old_mem hc))⟩

lemma reach.smulC (a : ℝ) (h : reach V j p) : reach V j (C a*p) := by
  obtain ⟨f,hf,b,c,hb,rfl⟩ := h
  exact ⟨_,hf.smulC a,b,c,hb,by rw [mul_comp,C_comp]⟩

lemma reach.move {a : ℝ} (h : reach V j p) (ha : a ≠ 0) (b : ℝ) :
    reach V j (p.comp (C a*X+C b)) := by
  obtain ⟨f,hf,d,e,hd,rfl⟩ := h
  refine ⟨_,hf,d*a,d*b+e,mul_ne_zero hd ha,?_⟩
  rw [comp_assoc,add_comp,mul_comp,C_comp,X_comp,C_comp,map_mul,map_add,map_mul]
  congr 1
  ring

#print axioms line.two
#print axioms reach.move
end
end MF25.FullOrbit
