module

public import RankCompetition.TR05.JetTerminalViews
public import RankCompetition.TR05.JetCircuitSeparation

/-!
A seed whose partial sums give prescribed basis vectors, and the stocks
provided by a view of this seed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Shelf

open Circuit
variable {A B : Type} {N s j u v : ℕ} {z w : Seed A B} {M : Desk A B N}

def inc (x : ℕ → A) : ℕ → A → ℝ
  | 0 => basisPoint (x 0)
  | p+1 => basisPoint (x (p+1)) - basisPoint (x p)

def seed (x : ℕ → A) (y : ℕ → B) (s : ℕ) : Seed A B :=
  ((fun a => package s fun i => inc x i.val a,
    fun b => package s fun i => inc y i.val b), (0,0))

theorem accumulated (x : ℕ → A) (f : ℕ → A → ℝ)
    (hf : ∀ p < s, f p = inc x p) (p : ℕ) (hp : p < s) :
    upto f p = basisPoint (x p) := by
  induction p with
  | zero => rw [upto_zero,hf _ hp,inc]
  | succ p ih =>
    rw [upto_succ,ih (by omega),hf _ hp,inc,add_comm,sub_add_cancel]

variable (x : ℕ → A) (y : ℕ → B)

theorem left (p : ℕ) (hp : p < s) :
    upto (dx (seed x y s)) p = basisPoint (x p) := by
  apply accumulated x _ _ p hp
  intro i hi
  exact funext fun a => package_coeff s (fun l => inc x l.val a) ⟨i,hi⟩

theorem right (p : ℕ) (hp : p < s) :
    upto (dy (seed x y s)) p = basisPoint (y p) := by
  apply accumulated y _ _ p hp
  intro i hi
  exact funext fun b => package_coeff s (fun l => inc y l.val b) ⟨i,hi⟩

theorem cell {p q : ℕ} (hp : p < s) (hq : q < s) :
    mainCell (seed x y s) p q = unitCell (x p) (y q) := by
  rw [mainCell,left _ _ p hp,right _ _ q hq,at_cell]

theorem steps (h : View N s j u v z (seed x y s) w M) :
    rich x y s (back M) := by
  constructor
  · intro m hm
    apply Submodule.sum_mem
    intro i hi
    have hi' := mem_range.mp hi
    rw [← cell x y (s:=s) (by omega) (by omega)]
    exact h.cell i (m-i) (by omega)
  intro p q hp hq
  rw [← cell x y hp (show q < s by omega),← cell x y (show p < s by omega) hq]
  exact h.step p q hp hq

variable [Fintype A] [Fintype B]

theorem spread {k : ℕ} (h : View N s j u v z (seed x y s) w M)
    (hv : 0 < v) (hx : Distinct x k) (hy : Distinct y s) :
    Stock (back M) (k*s) (rect x y k s) := by
  apply rect_rank hx hy
  intro p _ q hq
  have he := h.spread hv q hq (basisPoint (x p))
  rw [right x y q hq,at_cell] at he
  exact he

theorem own {t : Seed A B} (h : View N s j u v z t (sample x y j) M)
    (hx : Distinct x j) (hy : Distinct y j) :
    Stock (back M) (Fintype.card A*Fintype.card B - (Fintype.card A-j)*(Fintype.card B-j))
      (axes x y j) := by
  apply axes_stock hx hy
  · intro p hp b
    have he := h.ownX p hp (basisPoint b)
    rw [read_x x y hp,at_cell] at he
    exact he
  intro q hq a
  have he := h.ownY q hq (basisPoint a)
  rw [read_y x y hq,at_cell] at he
  exact he

end RankCompetition.TR05.Jet.Terminal.Shelf
