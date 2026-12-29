module

public import RankCompetition.NR01.GaleEightRows
public import RankCompetition.NR01.GaleEightTurn

/-! A cyclic certificate for every factorization with a small lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {D : Fin n → Face m} {u : Fin n}

theorem singleton (hn : Viable n m) (h : ∀ i, C.Carries (D i) i)
    (i j k l : Fin n) (a : Label m)
    (hi : turn u D i \ change (turn u D) j = {a})
    (hk : turn u D k \ change (turn u D) l = {a}) :
    slack n i (j+1) * slack n k (l+1) ≤ slack n i (l+1) * slack n k (j+1) := by
  choose w hw hw' he using fun t => C.row hn (h t)
  let v (y : Fin n) := C.entry a (u+y+1)
  have base (x y : Fin n) : slack n x (y+1) = ∑ b, w (u+x) b * C.entry b (u+y+1) := by
    rw [← shift_slack u,← add_assoc,he]
  have eqn (x y : Fin n) (ha : turn u D x \ change (turn u D) y = {a}) :
      slack n x (y+1) = w (u+x) a * v y := by
    rw [base,sum_eq_single a]
    · intro b _ hne
      by_cases hb : b ∈ D (u+x)
      · have ht : b ∈ change (turn u D) y := by
          by_contra he'
          exact hne (mem_singleton.mp (ha ▸ (mem_sdiff.mpr ⟨hb,he'⟩ :
            b ∈ turn u D x \ change (turn u D) y)))
        rw [C.change_held h (u := u) y b ht,mul_zero]
      rw [hw' _ b hb,zero_mul]
    simp
  have low (x y : Fin n) : w (u+x) a * v y ≤ slack n x (y+1) := by
    rw [base]
    exact single_le_sum (f := fun b => w (u+x) b * C.entry b (u+y+1))
      (fun b _ => mul_nonneg (hw _ _) (C.entry_nn _ _)) (mem_univ a)
  have pos (x y : Fin n) : 0 ≤ w (u+x) a * v y :=
    mul_nonneg (hw _ _) (C.entry_nn _ _)
  rw [eqn _ _ hi,eqn _ _ hk]
  exact (show w (u+i) a * v j * (w (u+k) a * v l) =
      w (u+i) a * v l * (w (u+k) a * v j) by ring).trans_le
    (mul_le_mul (low i l) (low k j) (pos k j) ((pos i l).trans (low i l)))

theorem report (hn : Viable n m) (h : ∀ i, C.Carries (D i) i) (u : Fin n) :
    Cycle C.plus C.slope (turn u D) := by
  refine ⟨fun _ => (h _).1,?_,?_,?_,C.singleton hn h⟩
  · intro i j he
    have hx := h (u+i)
    change D (u+i) = D (u+j) at he
    rw [he] at hx
    exact add_left_cancel (C.unique hn hx (h _))
  · intro i k hi hk hs
    have hx := (C.change_held h (u := u) i).below hs
    rcases (C.held_iff hn (h (u+k))).mp hx with he|he
    · exact hk (add_left_cancel (by simpa [add_assoc] using he.symm :
        u+k = u+(i+1)))
    exact hi (add_left_cancel (add_right_cancel he.symm))
  intro X Y hc
  have hs := C.cut_separates hn hc
  exact ⟨C.avoids hn h hs,C.avoids hn h (C.opposite hs)⟩

end Chart

theorem of_four (p : Pair n m) (hn : Viable n m) (hd : finrank ℝ p.dir ≤ 4) :
    Evidence n m := by
  obtain ⟨C⟩ := chart_exists p hn hd
  choose D hD using C.spoke (by have := hn.size; omega)
  refine ⟨C.plus,C.slope,C.sorted,?_⟩
  intro key
  obtain ⟨u,_,hu⟩ := univ.exists_min_image (fun i => key (D i)) univ_nonempty
  refine ⟨turn u D,C.report hn hD u,?_⟩
  intro i
  simp only [turn,add_zero]
  exact hu _ (mem_univ _)

end RankCompetition.NR01.Gale.Small
