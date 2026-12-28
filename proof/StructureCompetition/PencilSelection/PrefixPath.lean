module

public import StructureCompetition.PencilSelection.PathRows

/-!
# Interpolation of old readouts and actual monic operands

PAIR-OBSTRUCTION.md §6. Interpolate all eight prefix parameters
and the coefficients of old vectors in their moving bases. Each
monic twelve can be joined to another monic twelve while retaining
its degree and membership for every parameter value.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def prefixLine (P Q : Prefix) (t : ℝ) : Prefix :=
  ⟨blend P.d Q.d t,blend P.e Q.e t,blend P.h6 Q.h6 t,blend P.h5 Q.h5 t,
    blend P.h4 Q.h4 t,blend P.h3 Q.h3 t,blend P.h2 Q.h2 t,blend P.h1 Q.h1 t⟩

theorem prefixLine_left (P Q : Prefix) : prefixLine P Q 0 = P := by
  simp only [prefixLine,blend_left]

theorem prefixLine_right (P Q : Prefix) : prefixLine P Q 1 = Q := by
  simp only [prefixLine,blend_right]

theorem line_H (P Q : Prefix) : PathRows (fun t => (prefixLine P Q t).H) := by
  have h (n : ℕ) (a b : ℝ) := (path_const (X^n)).scale (along_blend a b)
  exact (path_const (X^8)).add ((((((h 6 P.h6 Q.h6).add (h 5 P.h5 Q.h5)).add
    (h 4 P.h4 Q.h4)).add (h 3 P.h3 Q.h3)).add (h 2 P.h2 Q.h2)).add
      ((path_const X).scale (along_blend P.h1 Q.h1)))

theorem line_L (P Q : Prefix) : PathRows (fun t => (prefixLine P Q t).L) :=
  (path_const (X^4)).add (((path_const (X^2)).scale (along_blend P.d Q.d)).add
    ((path_const X).scale (along_blend P.e Q.e)))

theorem line_T (P Q : Prefix) : PathRows (fun t => (prefixLine P Q t).T) :=
  (line_H P Q).mul (line_L P Q)

def Interpolates (S : ℝ → Reg) : Prop :=
  ∀ p ∈ S 0, ∀ q ∈ S 1, ∃ u : ℝ → ℝ[X], PathRows u ∧ u 0 = p ∧ u 1 = q ∧ ∀ t, u t ∈ S t

theorem interpolates_const (V : Reg) : Interpolates (fun _ => V) := by
  intro p hp q hq
  refine ⟨_,((path_const p).scale ((along_const 1).sub along_id)).add
      ((path_const q).scale along_id),by simp,by simp,?_⟩
  exact fun _ => V.add_mem (mul_C_mem _ hp) (mul_C_mem _ hq)

theorem Interpolates.augment {S : ℝ → Reg} {f : ℝ → ℝ[X]} (hs : Interpolates S)
    (hf : PathRows f) : Interpolates (fun t => augment (S t) (f t)) := by
  intro p hp q hq
  obtain ⟨a,ha,c,rfl⟩ := mem_augment.mp hp
  obtain ⟨b,hb,d,rfl⟩ := mem_augment.mp hq
  obtain ⟨u,hu,h₀,h₁,hm⟩ := hs a ha b hb
  refine ⟨_,hu.add (hf.scale (along_blend c d)),?_,?_,?_⟩
  · rw [blend_left,h₀,smul_eq_C_mul]
  · rw [blend_right,h₁,smul_eq_C_mul]
  exact fun t => (PencilSelection.augment _ _).add_mem (old_mem (hm t))
    (mul_C_mem _ (new_mem _ _))

theorem line_U (P Q : Prefix) : Interpolates (fun t => (prefixLine P Q t).U) :=
  (interpolates_const early).augment (line_H P Q)

theorem line_V (P Q : Prefix) : Interpolates (fun t => (prefixLine P Q t).V) :=
  (line_U P Q).augment (line_T P Q)

variable {P Q : Prefix} {p q : ℝ[X]}

theorem monic_offset (hp : p ∈ P.V) (hm : monicTwelve p) : p-P.T ∈ P.U := by
  have hd := monicTwelve_difference hp (T_mem P) hm ⟨monic_T _,degree_T _⟩
  rcases high_augment (bounded_U P) (show 8 < P.T.natDegree by rw [degree_T];decide)
    (P.V.sub_mem hp (T_mem P)) with h|h
  · exact h
  rw [degree_T] at h
  omega

theorem line_twelve (hp : p ∈ P.V) (hm : monicTwelve p)
    (hq : q ∈ Q.V) (hn : monicTwelve q) :
    ∃ u : ℝ → ℝ[X], PathRows u ∧ u 0 = p ∧ u 1 = q ∧
      ∀ t, u t ∈ (prefixLine P Q t).V ∧ monicTwelve (u t) := by
  obtain ⟨v,hv,h₀,h₁,hmem⟩ := line_U P Q (p-P.T)
    (by dsimp only; rw [prefixLine_left]; exact monic_offset hp hm) (q-Q.T)
    (by dsimp only; rw [prefixLine_right]; exact monic_offset hq hn)
  exact ⟨_,(line_T P Q).add hv,by rw [prefixLine_left,h₀,add_sub_cancel],
    by rw [prefixLine_right,h₁,add_sub_cancel],fun t => twelve_input _ (hmem t)⟩

end
end StructureCompetition.PencilSelection
