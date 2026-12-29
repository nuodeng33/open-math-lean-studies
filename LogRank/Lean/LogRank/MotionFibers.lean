module

public import LogRank.MotionCommon

/-! Count points in fibers without any restriction on the number or labeling of the orbits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × Y → Bool}
  {W U S : Finset (Q × Y)}

def supported (W : Finset (Q × Y)) (T : Finset Q) := ∀ u ∈ W, u.1 ∈ T

def over (W : Finset (Q × Y)) (a : Q) :=
  (W.filter (fun z => z.1 = a)).image Prod.snd

@[simp] theorem over_mem {a : Q} {y : Y} : y ∈ over W a ↔ (a,y) ∈ W := by
  rw [over,mem_image]
  constructor
  · rintro ⟨⟨x,z⟩,hh,hz⟩
    obtain ⟨hw,hx⟩ := mem_filter.mp hh
    change x = a at hx
    change z = y at hz
    rwa [← hx,← hz]
  exact fun hy => ⟨(a,y),mem_filter.mpr ⟨hy,rfl⟩,rfl⟩

theorem split_orbits (hs : supported W T) : W.card = ∑ a ∈ T, (over W a).card := by
  have hh : Set.MapsTo Prod.fst (W : Set (Q × Y)) (T : Set Q) := fun _ hx => hs _ hx
  rw [card_eq_sum_card_fiberwise hh]
  apply sum_congr rfl
  intro a _
  symm
  apply card_image_of_injOn
  intro u hu v hv he
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he

def part (W : Finset (Q × Y)) (T : Finset Q) := W.filter fun z => z.1 ∈ T

theorem part_over (W : Finset (Q × Y)) {a : Q} (ha : a ∈ T) : over (part W T) a = over W a := by
  ext y
  simp only [over_mem,part,mem_filter,ha,and_true]

structure Bundle [Fintype Y] (W : Finset (Q × Y)) (T : Finset Q) (b : ℕ) : Prop where
  support : supported W T
  big : ∀ a ∈ T, Fintype.card Y ≤ 2^b * (over W a).card

variable [Fintype Y]

theorem Bundle.total (h : Bundle W T b) : T.card * Fintype.card Y ≤ 2^b * W.card := by
  rw [split_orbits h.support,Finset.mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := T) (h.big)

theorem Bundle.part (h : Bundle W T b) (ht : T' ⊆ T) :
    Bundle (Motion.part W T') T' b := by
  refine ⟨fun _ he => (mem_filter.mp he).2,fun a ha => ?_⟩
  rw [part_over _ ha]
  exact h.big _ (ht ha)

theorem Bundle.live [Nonempty Y] (h : Bundle W T b) (ht : T.Nonempty) : W.Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos ht.card_pos Fintype.card_pos).trans_le h.total))

theorem Bundle.fiber [Nonempty Y] (h : Bundle W T b) {a : Q} (ha : a ∈ T) :
    (over W a).Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le (h.big _ ha)))

end LogRank.Motion
