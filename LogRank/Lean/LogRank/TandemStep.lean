module

public import LogRank.TandemHalf

/-! Averaging over the current rows chooses a single anchor for all tuples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tandem

open Finset
open scoped Classical
variable {X Y : Type} {A : Finset X} {B : X → Finset X} {h k p : ℕ}

theorem common_step (P : X → Finset Y) (U : Finset Y) (v : Fin k → Y)
    {x : X} (hx : x ∈ common P A U v) :
    common P A U v ∩ B x ⊆ common P (B x) (U ∩ P x) v := by
  intro z hz
  obtain ⟨hz',hzB⟩ := mem_inter.mp hz
  exact mem_filter.mpr ⟨hzB,fun j => mem_inter.mpr
    ⟨(mem_filter.mp hx).2 j,(mem_inter.mp ((mem_filter.mp hz').2 j)).2⟩⟩

theorem Progress.step [Fintype X] [Fintype Y] (hb : Progress A B h)
    (P : X → Finset Y) (U : Finset Y) (ha : 0 < weight P A U k (p+1)) :
    ∃ x ∈ A, weight P A U k (p+1) ≤
      2^(1+(h+1)*p) * (Fintype.card X * weight P (B x) (U ∩ P x) k p) := by
  have hn : A.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he, weight, common] at ha
  let w x := weight P (B x) (U ∩ P x) k p
  have he : weight P A U k (p+1) ≤ 2^(1+(h+1)*p) * ∑ x ∈ A, w x := by
    unfold w weight
    rw [sum_comm (s := A),mul_sum]
    apply sum_le_sum
    intro v _
    exact hb.moment (filter_subset _ _) p
      (fun x => (common P (B x) (U ∩ P x) v).card)
      (fun _ hx => card_le_card (common_step P U v hx))
  obtain ⟨x,hx,hm⟩ := exists_max_image A w hn
  refine ⟨x,hx,he.trans (Nat.mul_le_mul_left _ ?_)⟩
  calc
    _ ≤ ∑ _z ∈ A, w x := sum_le_sum hm
    _ = A.card * w x := by rw [sum_const,smul_eq_mul]
    _ ≤ Fintype.card X * w x := Nat.mul_le_mul_right _ (card_le_univ _)

end LogRank.Tandem
