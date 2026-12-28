module

public import StructureCompetition.BinaryForms.Orbit

/-! The orbit label records the projective contact count and whether an even form keeps a single sign. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P Q : ℝ[X]} {f g : ℝ → ℝ} {e a : ℝ} {z : Bool}

def SingleSign (f : ℝ → ℝ) := ∀ x y, 0≤f x*f y

theorem Related.single (h : Related f g) (hg : SingleSign g) : SingleSign f := by
  obtain ⟨a,b,e,_,_,he⟩ := h
  intro x y
  rw [he,he,mul_mul_mul_comm,←sq]
  exact mul_nonneg (sq_nonneg _) (hg _ _)

theorem Related.single_iff (h : Related f g) : SingleSign f ↔ SingleSign g :=
  ⟨h.symm.single,h.single⟩

def label (d : ℕ) (P : ℝ[X]) : ℕ × Bool := by
  classical
  exact ((contacts d P).ncard,decide (Even d ∧ SingleSign (traceForm d P)))

theorem label_eq :
    label d P=(k,z) ↔ (contacts d P).ncard=k ∧
      ((Even d ∧ SingleSign (traceForm d P)) ↔ z=true) := by
  classical
  rw [label,Prod.mk.injEq,Bool.eq_iff_iff,decide_eq_true_eq]

theorem label_invariant (hp : spectral d P=1) (hq : spectral d Q=1)
    (h : Related (traceForm d P) (traceForm d Q)) : label d P=label d Q := by
  classical
  exact Prod.ext (same_contact_count hp hq h)
    (Bool.eq_iff_iff.mpr (by simp only [label,decide_eq_true_eq,h.single_iff]))

def orientation (z : Bool) : ℝ := if z then 1 else -1

def reference (d k : ℕ) (z : Bool) : ℝ → ℝ :=
  if k=0 then fun _ => 1 else
  if k=1 then fun t => cos t^d else
  if k=2 then fun t => cos t^d+orientation z*sin t^d else
  traceForm d (regular d k (orientation z) 0)

structure Represents (d : ℕ) (P : ℝ[X]) (k : ℕ) (z : Bool) : Prop where
  key : label d P=(k,z)
  equivalent : Related (traceForm d P) (reference d k z)

theorem signed_relation (d : ℕ) (P : ℝ[X]) (ha : |a|=1) :
    Related (traceForm d (a • P)) (traceForm d P) :=
  ⟨a,0,1,abs_ne_zero.mp (ha.trans_ne one_ne_zero),abs_one,fun t => by
    rw [trace_scale,one_mul,add_zero]⟩

theorem Represents.signed (h : Represents d P k z) (hp : spectral d P=1) (ha : |a|=1) :
    Represents d (a • P) k z := by
  have hu : spectral d (a • P)=1 := by rw [spectral_scale,ha,hp,mul_one]
  exact ⟨(label_invariant hu hp (signed_relation _ _ ha)).trans h.key,
    (signed_relation _ _ ha).trans h.equivalent⟩

end
end StructureCompetition.BinaryForms
