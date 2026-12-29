module

public import RankCompetition.NR01.GaleEightCuts
public import RankCompetition.NR01.GaleGeomRotate

/-! Cyclic changes, including the closing seam. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Real

variable {n m : ℕ} [NeZero n] {p : Pair n m}

omit [NeZero n] in
theorem expression (i j : Fin n) :
    slack n i j = cos (theta n) -
      ((cos (theta n) * (root i).re - sin (theta n) * (root i).im) * (root j).re +
        (sin (theta n) * (root i).re + cos (theta n) * (root i).im) * (root j).im) := by
  have ht : slack n i j = cos (theta n) - cos (theta n + ray i - ray j) := by
    unfold slack entry ray
    push_cast
    congr 2
    ring
  rw [ht,cos_sub,cos_add,sin_add,root_re,root_im,root_re,root_im]

theorem shift_slack (u i j : Fin n) : slack n (u+i) (u+j) = slack n i j := by
  have he := Real.sin_sq_add_cos_sq (ray u)
  rw [← root_re,← root_im] at he
  rw [expression,expression,Odd.Cubic.add_root,Odd.Cubic.add_root]
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination -((cos (theta n) * (root i).re - sin (theta n) * (root i).im) *
    (root j).re + (sin (theta n) * (root i).re + cos (theta n) * (root i).im) *
    (root j).im) * he

def turn (u : Fin n) (D : Fin n → Face m) (i : Fin n) := D (u+i)

namespace Chart

variable (C : Chart p) {D : Fin n → Face m} {u : Fin n} {X Y : Face m}

theorem change_held (h : ∀ i, C.Carries (D i) i) (i : Fin n) :
    C.Held (change (turn u D) i) (u+i+1) := by
  apply Held.union
  · exact (h _).2.2
  rw [add_assoc]
  exact (h _).2.1

theorem avoids (hn : Viable n m) (h : ∀ i, C.Carries (D i) i) (hs : C.Separates X Y) :
    Avoids (turn u D) X Y := by
  obtain ⟨f,hf,hne,hx,hy⟩ := hs
  intro i j k l hij hjk hkl hi hj hk hl
  have hz := (rotate_wave hf (u+1)).no_alternate (by have := hn.size; omega)
    hij hjk hkl
    (hx _ (by rw [add_right_comm]; exact (C.change_held h (u := u) i).below hi))
    (hy _ (by rw [add_right_comm]; exact (C.change_held h (u := u) j).below hj))
    (hx _ (by rw [add_right_comm]; exact (C.change_held h (u := u) k).below hk))
    (hy _ (by rw [add_right_comm]; exact (C.change_held h (u := u) l).below hl))
  apply hne
  funext x
  simpa using hz (x-(u+1))

end Chart

end RankCompetition.NR01.Gale.Small
