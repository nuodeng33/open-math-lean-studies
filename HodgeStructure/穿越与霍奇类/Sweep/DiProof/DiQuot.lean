import DiSplit

/-! Detect zero charge in the doubled group, then bound each minimal block
by the cardinality of the actual cyclic quotient. -/
namespace DiQuot
open Finset DiFlow DiHalf DiMinimal
variable {d : ℕ} {I : Type*}
def π (d : ℕ) : ZMod (2*d) →+* ZMod d :=
  ZMod.castHom (Nat.dvd_mul_left d 2) (ZMod d)

variable [NeZero (2*d)] {E : Finset I} {w : I → ZMod (2*d)}

theorem vanish (x : ZMod (2*d)) : π d x = 0 ↔ x = 0 ∨ x = d := by
  constructor
  · intro h
    have h' : (x.val : ZMod d) = 0 := by
      rw [← map_natCast (π d),ZMod.natCast_zmod_val,h]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h'
    by_cases hx : x.val = 0
    · left
      simpa [hx] using (ZMod.natCast_zmod_val x).symm
    · right
      exact (ZMod.natCast_zmod_val x).symm.trans <|
        congrArg (fun z : ℕ => (z : ZMod (2*d))) (Nat.eq_of_dvd_of_lt_two_mul hx hd x.val_lt)
  · rintro (rfl|rfl)
    · exact map_zero _
    · rw [map_natCast,ZMod.natCast_self]

omit [NeZero (2*d)] in
theorem sumFree (A : Finset I) (z : I → ZMod d)
    (free : ∀ B ⊆ A, B.Nonempty → (∑ i ∈ B, z i) ≠ 0) :
    A.card+1 ≤ (sums z A).card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa using card_pos.mpr (seed z (∅ : Finset I))
  | @insert i B hi ih =>
    have hb := subset_insert i B
    have h := ih (fun C sub => free C (sub.trans hb))
    have hi0 : -z i ∉ sums z B := by
      intro hh
      obtain ⟨C,hc,eq⟩ := memSums.mp hh
      apply free _ (insert_subset_insert i hc) (insert_nonempty _ _)
      rw [sum_insert (show i ∉ C from fun m => hi (hc m)),eq,add_neg_cancel]
    have he : (sums z B).image (fun x => x + z i) ⊂ sums z (insert i B) := by
      apply (ssubset_iff_of_subset ?_).mpr
      · refine ⟨0,memSums.mpr ⟨∅,empty_subset _,sum_empty⟩,?_⟩
        intro hm
        obtain ⟨x,hx,eq⟩ := mem_image.mp hm
        exact hi0 (eq_neg_of_add_eq_zero_left eq ▸ hx)
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact shift hi z _ hy
    have hcard := card_lt_card he
    rw [card_image_of_injective _ (fun _ _ e => add_right_cancel e)] at hcard
    rw [card_insert_of_notMem hi]
    omega

theorem bound (h : ∀ A ⊂ E, A.Nonempty → π d (∑ i ∈ A, w i) ≠ 0) :
    E.card ≤ d := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt (halfPos (d:=d))⟩
  by_cases he : E.Nonempty
  · obtain ⟨i,hi⟩ := he
    let z : I → ZMod d := fun i => π d (w i)
    have hh := sumFree (E.erase i) z (by
      intro B sub hb
      have he : B ⊂ E :=
        (ssubset_iff_of_subset (sub.trans (erase_subset _ _))).mpr
          ⟨i,hi,fun m => notMem_erase i E (sub m)⟩
      have hh := h B he hb
      rw [map_sum] at hh
      exact hh)
    have hc := card_le_univ (sums z (E.erase i))
    rw [ZMod.card] at hc
    rw [card_erase_add_one hi] at hh
    exact hh.trans hc
  · simp [not_nonempty_iff_eq_empty.mp he]

end DiQuot
