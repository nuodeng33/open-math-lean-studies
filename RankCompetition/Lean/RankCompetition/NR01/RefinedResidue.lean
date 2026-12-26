module

public import RankCompetition.NR01.RefinedCover
public import RankCompetition.NR01.RefinedDigit

/-!
The two forbidden residues can be tested by an ordinary covering
of a smaller slack matrix. A cyclic wrap at the final side of the
large polygon will be handled separately.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

variable [NeZero q]

def slot (q i : ℕ) [NeZero q] : Fin q := ⟨i%q,Nat.mod_lt i (NeZero.pos q)⟩

theorem succ_slot (i : ℕ) : incident (slot q i) (slot q (i+1)) := by
  have hh : (i+1)%q = (i%q+1)%q := by rw [Nat.mod_add_mod]
  have hx := Nat.mod_lt i (NeZero.pos q)
  unfold incident slot
  dsimp only
  rw [hh]
  rcases lt_or_eq_of_le (show i%q+1 ≤ q by omega) with h|h
  · exact .inr (.inl (Nat.mod_eq_of_lt h).symm)
  exact .inr (.inr ⟨h,by rw [h,Nat.mod_self]⟩)

theorem slot_cases {i j : ℕ} (h : incident (slot q i) (slot q j)) :
    (i : ZMod q) = j ∨ ((i+1 : ℕ) : ZMod q) = j := by
  rw [ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff]
  change i%q = j%q ∨ (i+1)%q = j%q
  unfold incident slot at h
  dsimp only at h
  rcases h with e|e|⟨e,hz⟩
  · exact .inl e
  · exact .inr (by rw [← Nat.mod_add_mod,e,Nat.mod_mod])
  exact .inr (by rw [← Nat.mod_add_mod,e,hz,Nat.mod_self])

structure Screen (q r : ℕ) where
  family : Family q (Fin r)
  hit : ∀ i j, (∃ k, family.hits i j k) ↔ ¬ incident i j

omit [NeZero q] in
theorem screen (hq : 3 ≤ q) : Nonempty (Screen q (prediction q)) := by
  obtain ⟨u,v,hu,hv,he⟩ := upper q hq
  refine ⟨⟨⟨fun i a => 0 < u i a, fun j a => 0 < v a j⟩,?_⟩⟩
  intro i j
  constructor
  · rintro ⟨a,ha,hb⟩ hij
    have hz := (zero_iff hq i j).mpr hij
    rw [he] at hz
    exact (lt_of_lt_of_le (mul_pos ha hb) (single_le_sum
      (f:=fun k => u i k * v k j) (fun k _ => mul_nonneg (hu i k) (hv k j)) (mem_univ a))).ne hz.symm
  intro hij
  by_contra hh
  apply ((zero_iff hq i j).not.mpr hij)
  rw [he]
  apply sum_eq_zero
  intro a _
  by_cases h : 0 < u i a
  · have hw : ¬0 < v a j := fun w => hh ⟨a,h,w⟩
    rw [le_antisymm (not_lt.mp hw) (hv a j),mul_zero]
  rw [le_antisymm (not_lt.mp h) (hu i a),zero_mul]

end RankCompetition.NR01.Refined
