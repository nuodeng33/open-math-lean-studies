import AbFill

namespace ArrowBudget

def qtr (x : ℚ) := x = 1/4 ∨ x = 1/2 ∨ x = 3/4

def quarters (L : Table) : Prop := ∀ s ∈ L, qtr s.1 ∧ qtr s.2

def tag (x s : Step) : ℤ := if x = s then 1 else 0

theorem tight {L : Table} {a b r : ℤ} (h : Fits a b r L)
    (k : (L.length : ℤ) = 2*b-r) (H : quarters L) (s : Step) (e : s ∈ L) :
    s = up ∨ s = down ∨ s = cross := by
  have T := price h
  have f := (clean L).2.mp (by omega) s e
  have g := (h.1 s e).2.2.2.2
  obtain ⟨i,j⟩ := H s e
  rcases s with ⟨x,y⟩
  change qtr x at i
  change qtr y at j
  rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
      first | (norm_num [up,down,cross]; done) | (norm_num at g; done) |
        (norm_num [degree,flow,cut,fine] at f)

theorem unique_count (L : Table)
    (h : ∀ s ∈ L, s = up ∨ s = down ∨ s = cross) (f : Step → ℤ) :
    mass L f =
      mass L (tag up) * f up + mass L (tag down) * f down + mass L (tag cross) * f cross := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have k := ih (fun t e => h t (List.mem_cons_of_mem _ e))
    simp only [mass_cons,k]
    rcases h s List.mem_cons_self with rfl|rfl|rfl <;>
      norm_num [tag,up,down,cross] <;> ring

theorem equality {L : Table} {a b r : ℤ} (h : Fits a b r L)
    (k : (L.length : ℤ) = 2*b-r) (H : quarters L) :
    mass L (tag up) = b-r ∧ mass L (tag down) = a+r ∧ mass L (tag cross) = b-a-r := by
  have x := h.2.2 (1/4)
  have y := h.2.2 (3/4)
  have z := h.2.1
  rw [unique_count L (tight h k H)] at x y z
  norm_num [goal,pt,flow,degree,up,down,cross] at x y z
  unfold up down cross
  omega

end ArrowBudget
