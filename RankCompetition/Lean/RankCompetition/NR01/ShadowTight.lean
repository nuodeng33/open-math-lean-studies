module

public import RankCompetition.NR01.ShadowGap

/-!
# Choosing the first label of a consecutive block
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

variable (C : Wheel W b)

def positions : Finset ℕ := P.L.image (fun r => C.num (P.v r))

@[simp] theorem mem_positions {t : ℕ} :
    t ∈ P.positions C ↔ ∃ r ∈ P.L, C.num (P.v r) = t := mem_image

theorem positions_card : (P.positions C).card = P.L.card := by
  apply card_image_of_injOn
  intro a ha d hd e
  by_contra ne
  exact P.center_ne ha hd ne (C.num_inj e)

theorem outside_positions (hi : i ∈ P.L) (hk : k ∈ P.T) :
    C.num (F.next (P.v i) k) ∉ P.positions C := by
  intro h
  obtain ⟨l,hl,e⟩ := (P.mem_positions C).mp h
  exact P.outside_center F hi hk hl (C.num_inj e).symm

include M F in
theorem tight_prefix (h : P.touching C) (hz : 0 ∈ P.positions C)
    (hn : 41 ∉ P.positions C) : P.positions C = range P.L.card := by
  have hc := P.tight_consecutive (C.picture F M) F (by decide) (C.circular F M)
    (C.marked F M P) ((P.touching_iff M F C).mpr h)
  obtain ⟨a,ha,he⟩ := (P.mem_positions C).mp hz
  have interval {j t : ℕ} (hj : j ∈ P.positions C) (ht : t < j) : t ∈ P.positions C := by
    obtain ⟨d,hd,hj⟩ := (P.mem_positions C).mp hj
    by_contra hh
    have ht' : 0 < t := Nat.pos_of_ne_zero fun h' => hh (h'.symm ▸ hz)
    let f (l : I) := if C.num (P.v l) < t then a else d
    have hneq (l : I) (hl : l ∈ P.L) : C.num (P.v l) ≠ t :=
      fun e => hh ((P.mem_positions C).mpr ⟨l,hl,e⟩)
    have hside : ∀ s ∈ P.L, ∀ r ∈ P.L,
        C.proj (P.v r).val = Gon.spin 42 * C.proj (P.v s).val → f s = f r := by
      intro s hs r hr eq
      have hb : C.num (P.v s) ≠ 41 :=
        fun e => hn ((P.mem_positions C).mpr ⟨s,hs,e⟩)
      have e := congrArg Fin.val (C.spin_iff.mp eq)
      rw [Fin.val_add] at e
      change C.num (P.v r) = (C.num (P.v s) + 1) % 42 at e
      have := hneq r hr
      have := C.bound (P.v s)
      have hiff : C.num (P.v s) < t ↔ C.num (P.v r) < t := by omega
      unfold f
      simp only [hiff]
    have hEq : a = d := by
      have he' := hc f hside a ha d hd
      simpa [f,he,hj,ht',ht.not_gt] using he'
    rw [hEq] at he
    omega
  apply eq_of_subset_of_card_le
  · intro j hj
    have hsub : range (j+1) ⊆ P.positions C := by
      intro t ht
      have := mem_range.mp ht
      rcases (show t ≤ j by omega).eq_or_lt with e|e
      · exact e.symm ▸ hj
      exact interval hj e
    have hle := card_le_card hsub
    rw [card_range,P.positions_card] at hle
    exact mem_range.mpr hle
  rw [card_range,P.positions_card]

theorem shift_head (i : I) (hi : i ∈ P.L) :
    0 ∈ P.positions (C.shift (C.index (P.v i))) := by
  refine (P.mem_positions _).mpr ⟨i,hi,?_⟩
  simp [Wheel.num]

include M F in
theorem choose_chart (h : P.touching C) :
    ∃ D : Wheel W b, P.positions D = range P.L.card := by
  have hsize : P.L.card < 42 := by
    have h' := card_le_card P.subset
    rw [P.big,F.full.dim] at h'
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  obtain ⟨d,hd,_,he⟩ := P.end_label (C.picture F M) hsize (C.marked F M P)
    (fun _ => a) (fun _ _ _ _ _ => rfl) ha
  let D := (C.shift (C.index (P.v d))).back
  have ht : P.touching D :=
    (P.touching_back _).mpr ((P.touching_shift _ _).mpr h)
  refine ⟨D,P.tight_prefix M F D ht ?_ ?_⟩
  · refine (P.mem_positions _).mpr ⟨d,hd,?_⟩
    simp [Wheel.num,D]
  intro hn
  obtain ⟨r,hr,heq⟩ := (P.mem_positions _).mp hn
  apply he r hr
  apply C.spin_iff.mpr
  unfold D at heq
  rw [Wheel.num_back,Wheel.num_shift] at heq
  apply Fin.ext
  rw [Fin.val_add]
  change C.num (P.v r) = (C.num (P.v d) + 1) % 42
  have := C.bound (P.v r)
  have := C.bound (P.v d)
  unfold Wheel.num at *
  omega

theorem from_zero (h0 : C.num (P.v i) = 0) (hi : i ∈ P.L)
    (hn : 41 ∉ P.positions C) :
    ∃ k ∈ P.T, C.num (F.next (P.v i) k) = 41 := by
  let z := C.index.symm 41
  have hz : C.index z = 41 := C.index.apply_symm_apply _
  have hl : Linked z (P.v i) := C.step F (by
    apply Fin.ext
    rw [hz]
    exact h0)
  obtain ⟨k,hk,he⟩ := P.exterior_step F hi
    (hl.reverse ((F.full.card _).trans (F.full.card _).symm)) (by
      intro s hs e
      apply hn
      refine (P.mem_positions C).mpr ⟨s,hs,?_⟩
      rw [← e]
      exact congrArg Fin.val hz)
  exact ⟨k,hk,by rw [he]; exact congrArg Fin.val hz⟩

end Packet

end RankCompetition.NR01.Odd.Slice
