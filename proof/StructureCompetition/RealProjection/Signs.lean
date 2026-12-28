module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-! Sign agreement and weak contact with the boundary of a sign condition. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

def SameSign (a b : ℝ) := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

def Compatible (a b : ℝ) := b = 0 ∨ SameSign a b

variable {a b c d : ℝ}

namespace SameSign

@[refl] theorem refl (a : ℝ) : SameSign a a := ⟨Iff.rfl,Iff.rfl⟩

@[symm] theorem symm (h : SameSign a b) : SameSign b a := ⟨h.1.symm,h.2.symm⟩

theorem trans (h : SameSign a b) (g : SameSign b c) : SameSign a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem zero (h : SameSign a b) : a = 0 ↔ b = 0 := by
  unfold SameSign at h
  constructor <;> intro e <;> subst_vars <;> grind

theorem ne (h : SameSign a b) : a ≠ 0 ↔ b ≠ 0 := not_congr h.zero

theorem mul (h : SameSign a b) (g : SameSign c d) : SameSign (a*c) (b*d) := by
  simp only [SameSign,mul_pos_iff,mul_neg_iff,h.1,h.2,g.1,g.2,and_self,iff_self]

theorem pow (h : SameSign a b) (n : ℕ) : SameSign (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem inv (h : SameSign a b) : SameSign a⁻¹ b⁻¹ := by simpa [SameSign] using h

theorem cancel (h : SameSign a b) (ha : a ≠ 0) (g : SameSign (a*c) (b*d)) :
    SameSign c d := by
  simpa only [inv_mul_cancel_left₀ ha,inv_mul_cancel_left₀ (h.ne.mp ha)] using h.inv.mul g

theorem compatible (h : SameSign a b) : Compatible a b := Or.inr h

theorem strict_pos (ha : 0 < a) (hb : 0 < b) : SameSign a b :=
  ⟨iff_of_true ha hb,iff_of_false ha.not_gt hb.not_gt⟩

theorem strict_neg (ha : a < 0) (hb : b < 0) : SameSign a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt,iff_of_true ha hb⟩

end SameSign

namespace Compatible

lemma transfer (h : SameSign a b) (g : SameSign c d) :
    Compatible a c ↔ Compatible b d := by
  rw [Compatible,Compatible,g.zero]
  exact or_congr_right ⟨fun e => h.symm.trans (e.trans g),fun e => h.trans (e.trans g.symm)⟩

lemma between (h : Compatible a b) (e : c ∈ uIoo a b) : SameSign a c := by
  simp only [Compatible,SameSign] at h ⊢
  rcases le_total a b with hle|hle
  · change min a b < c ∧ c < max a b at e
    rw [min_eq_left hle,max_eq_right hle] at e
    grind
  change min a b < c ∧ c < max a b at e
  rw [min_eq_right hle,max_eq_left hle] at e
  grind

lemma closed (a : ℝ) : IsClosed {y | Compatible a y} := by
  rcases lt_trichotomy a 0 with h|h|h
  · have he : {y | Compatible a y} = Iic 0 := by
      ext y
      simp only [Compatible,SameSign,Set.mem_ofPred_eq,Set.mem_Iic]; grind
    rw [he]
    exact isClosed_Iic
  · subst a
    have he : {y | Compatible 0 y} = {0} := by
      ext y
      simp only [Compatible,SameSign,Set.mem_ofPred_eq,Set.mem_singleton_iff]; grind
    rw [he]
    exact isClosed_singleton
  · have he : {y | Compatible a y} = Ici 0 := by
      ext y
      simp only [Compatible,SameSign,Set.mem_ofPred_eq,Set.mem_Ici]; grind
    rw [he]
    exact isClosed_Ici

end Compatible

end

end StructureCompetition.RealProjection
