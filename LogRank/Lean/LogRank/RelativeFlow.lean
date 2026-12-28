module

public import LogRank.RelativePotential

/-! The endpoint price is proportional to the mass of the
tested color, up to logarithms. At a zero-mass endpoint it
vanishes. Match the actual states here. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

variable {P : I → X → ℝ} {Q : I → Y → ℝ} {T : Potential X Y}

variable {Z : Type} [Fintype Z]

def Move.decrease (M : Move X Y) (F : Matrix X Y ℝ) :=
  reduction F M.weight M.P M.Q

def meanAt (F : Matrix X Y ℝ) (v : State X Y) := pair F v.left v.right

def priceAt (n : ℕ) (e : ℝ) := 2*e*(log n-log e)

theorem Relative.move (h : Relative F n T) (M : Move X Y) :
    M.decrease F ≤ ∑ i, M.weight i*(read T (M.start i) - read T (M.stop i)) := by
  simp only [mul_sub,sum_sub_distrib]
  exact h.pay M.weight M.P M.Q M.mass M.okP M.okQ

structure Route (M : J → Move X Y) (v : Z → State X Y)
    (s t : ∀ j, Fin (M j).count → Z) : Prop where
  enter : ∀ j i, (M j).start i = v (s j i)
  exit : ∀ j i, (M j).stop i = v (t j i)

def totalDrop (F : Matrix X Y ℝ) (W : J → ℝ) (M : J → Move X Y) :=
  ∑ j, W j * (M j).decrease F

def endpointCost (F : Matrix X Y ℝ) (n : ℕ) (v : Z → State X Y) (net : Z → ℝ) :=
  ∑ z, |net z| * priceAt n (meanAt F (v z))

variable {W : J → ℝ} {M : J → Move X Y} {v : Z → State X Y}
    {s t : ∀ j, Fin (M j).count → Z}

theorem Relative.flow (h : Relative F n T) (hw : ∀ j, 0 ≤ W j) (hr : Route M v s t) :
    totalDrop F W M ≤ endpointCost F n v (net W M s t) := by
  have hh j : W j*(M j).decrease F ≤ W j*∑ i, (M j).weight i*
      (read T (v (s j i)) - read T (v (t j i))) := by
    apply mul_le_mul_of_nonneg_left _ (hw j)
    simpa only [hr.enter,hr.exit] using h.move (M j)
  apply (sum_le_sum fun j _ => hh j).trans
  rw [account W M s t (fun z => read T (v z))]
  exact sum_le_sum fun z _ => (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h.bound _ _ (v z).left_ok (v z).right_ok) (abs_nonneg _)))

theorem width_flow [Nonempty X] (hf : ∀ x y, F x y ≤ 1) (hn : Width F n)
    (hw : ∀ j, 0 ≤ W j) (hr : Route M v s t) :
    totalDrop F W M ≤ endpointCost F n v (net W M s t) := by
  obtain ⟨T,ht⟩ := relative hf hn
  exact ht.flow hw hr

end LogRank.Saddle
