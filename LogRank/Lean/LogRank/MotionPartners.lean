module

public import LogRank.MotionEdges

/-! Starting points with few balanced partners already supply a comparison on many orbits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × Y → Bool}
  {W U S : Finset (Q × Y)}

def many (f : X → Q × Y → Bool) (A : Finset X) (W : Finset (Q × Y)) (u : Q × Y) :=
  (over W u.1).card ≤ 2 * ((over W u.1).filter fun z =>
    balanced f A (size f A W) u (u.1,z)).card

variable [Fintype Y]

def badEdges (f : X → Q × Y → Bool) (A : Finset X) (W U : Finset (Q × Y)) :=
  (U ×ˢ univ).filter fun p =>
    tip p ∈ W ∧ ¬balanced f A (size f A W) p.1 (tip p)

theorem bad_count (hw : Bundle W T b) (hs : U ⊆ W)
    (hf : ∀ u ∈ U, ¬many f A W u) :
    U.card * Fintype.card Y ≤ 2^(b+1)*(badEdges f A W U).card := by
  let E := badEdges f A W U
  have he : supported E U := fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  rw [split_orbits he,Finset.mul_sum]
  have hi (u) (hu : u ∈ U) : Fintype.card Y ≤ 2^(b+1) * (over E u).card := by
    let P := fun z => balanced f A (size f A W) u (u.1,z)
    have hc : over W u.1 ⊆ ((over W u.1).filter P) ∪ over E u := by
      intro z hz
      by_cases h : P z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (over_mem.mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨hu,mem_univ _⟩,over_mem.mp hz,h⟩))
    have ht := (either_half _ _ _ hc).resolve_left (hf _ hu)
    rw [pow_succ,mul_assoc]
    exact (hw.big _ (hw.support _ (hs hu))).trans (Nat.mul_le_mul_left _ ht)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hi

theorem bad_hit (hw : Bundle W T b) (hs : U ⊆ W) (hm : W.card ≤ 2^d * U.card)
    (hf : ∀ u ∈ U, ¬many f A W u) :
    Hit f A T (b+d+(b+1)+1) := by
  let E := badEdges f A W U
  have he (p) (hp : p ∈ E) : p.1 ∈ W := hs (mem_product.mp (mem_filter.mp hp).1).1
  obtain ⟨R,hr,D,hd,a,h₁,h₂,hc⟩ := silence_all (f := f) (A := A) he
    (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => (mem_filter.mp hp).2.2)
  refine ⟨R,hr,D,a,?_,?_,fun p hp => hw.support _ (he _ (hd hp)),hc⟩
  · exact h₁.trans (Nat.mul_le_mul_right _ (by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  rw [sq,← mul_assoc]
  have hu := Nat.mul_le_mul_right (Fintype.card Y) (combine hw.total hm)
  rw [mul_assoc (2^(b+d))] at hu
  exact combine (combine hu (bad_count hw hs hf)) (show E.card ≤ 2^1 * D.card by simpa only [pow_one] using h₂)

end LogRank.Motion
