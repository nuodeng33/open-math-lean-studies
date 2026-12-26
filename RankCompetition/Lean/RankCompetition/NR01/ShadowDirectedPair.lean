module

public import RankCompetition.NR01.ShadowPush

/-!
# The terminal rows of a block have opposing orientations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

theorem strict_change (g : F.Gate U t a b) (hx : x ∈ F.block U)
    (hax : incidentAt a x) (hay : incidentAt a y) (hn : x ≠ y)
    (hci : incidentAt i x) (hcy : ¬incidentAt i y)
    (hz : j ∈ F.block U) (hl : incidentAt b j) {w : Fin n}
    (hw : incidentAt b w) (hne : j ≠ w) :
    slack n i j * slack n a w < slack n i w * slack n a j := by
  have hxy := F.push_side g hx hax hay hn
  have hjw := F.push_side g.swap hz hl hw hne
  have hsub := F.contact.mpr hci
  have ht : t ∈ F.B i := by
    by_contra e
    exact hcy (F.contact.mp (fun _ hs =>
      hxy.kept (mem_erase.mpr ⟨fun he => e (he ▸ hs),hsub hs⟩)))
  have hpos : 0 < slack n a j :=
    ((upper n F.size).nonneg _ _).lt_of_ne fun e =>
      F.gate_disjoint g ((zero_at F.size).mp e.symm) hl
  obtain ⟨c,_,he,h⟩ := F.same_ratio g hjw
  rw [he a g.left,mul_left_comm,← mul_assoc c]
  exact mul_lt_mul_of_pos_right (h i (hsub.trans (F.mem_block.mp hx)) ht) hpos

theorem forward_pair (g : F.Gate U t a b) (ha : a ∈ F.block U) (hb : b ∈ F.block U) :
    False := by
  have hac : incidentAt (a-1) a := Or.inr (sub_add_cancel _ _).symm
  have han : ¬incidentAt (a-1) (a+1) := by
    rintro (h|h)
    · have ht := congrArg (· + 1) h
      rw [sub_add_cancel] at ht
      exact (cyclic_step F.size a).2 ht.symm
    rw [sub_add_cancel] at h
    exact (cyclic_step F.size a).1 h.symm
  have h := F.strict_change g ha (Or.inl rfl) (Or.inr rfl) (cyclic_step F.size _).1
    hac han hb (Or.inl rfl) (Or.inr rfl) (cyclic_step F.size _).1
  have he := order_pair F.size (a-1) b
  rw [sub_add_cancel] at he
  exact h.not_ge (by rw [mul_comm (slack n (a-1) b)]; exact he)

theorem backward_pair (g : F.Gate U t a b) (ha : a+1 ∈ F.block U) (hb : b+1 ∈ F.block U) :
    False := by
  have hac : incidentAt (a+1) (a+1) := Or.inl rfl
  have han : ¬incidentAt (a+1) a :=
    fun h => h.elim (cyclic_step F.size a).1 (cyclic_step F.size a).2
  have h := F.strict_change g ha (Or.inr rfl) (Or.inl rfl) (cyclic_step F.size _).1.symm
    hac han hb (Or.inr rfl) (Or.inl rfl) (cyclic_step F.size _).1.symm
  have he := order_pair F.size a b
  exact h.not_ge (by rw [mul_comm (slack n (a+1) b)]; exact he)

theorem oriented (g : F.Gate U t a b) (hi : i ∈ F.block U) (hj : j ∈ F.block U)
    (hai : incidentAt a i) (hbj : incidentAt b j) :
    root i * root j = spin n * root a * root b := by
  rcases hai with rfl|rfl <;> rcases hbj with rfl|rfl
  · exact (F.forward_pair g hi hj).elim
  · rw [step]; ring
  · rw [step]
  exact (F.backward_pair g hi hj).elim

end Joint

end RankCompetition.NR01.Odd.Cubic
