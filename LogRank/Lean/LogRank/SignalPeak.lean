module

public import LogRank.GibbsResponse

/-! Existence of a pair of simultaneous best responses maximizing
the full two-input objective, despite the lack of joint concavity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def surplus (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) :=
  expectation W u v - (relative u p + relative v q)

structure Peak (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) : Prop where
  left : Law u
  right : Law v
  best : ∀ x y, Law x → Law y → surplus W p q x y ≤ surplus W p q u v

theorem peak (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    ∃ u v, Peak W p q u v := by
  let A (x : X) (_ : Y) := Real.log (p x)
  let B (_ : X) (y : Y) := Real.log (q y)
  let L := (4:ℝ) • (W+A+B)
  have he (u : X → ℝ) (v : Y → ℝ) (hu : Law u) (hv : Law v) :
      value L u v = 4*surplus W p q u v := by
    have hp : expectation A u v = avg (fun x => u x * Real.log (p x)) :=
      expect_x _ hv (fun x => Real.log (p x))
    have hq : expectation B u v = avg (fun y => v y * Real.log (q y)) :=
      (expectation_swap B u v).symm.trans (expect_x _ hu (fun y => Real.log (q y)))
    unfold L
    rw [value,expect_mul,expect_add,expect_add,hp,hq,surplus,relative,relative]
    ring
  obtain ⟨u,v,hh⟩ := optimize L
  refine ⟨u,v,hh.left,hh.right,fun x y hx hy => ?_⟩
  have ht := hh.best x y hx hy
  rw [he _ _ hx hy,he _ _ hh.left hh.right] at ht
  linarith only [ht]

omit [Nonempty X] [Nonempty Y] in
theorem Peak.swap (e : Peak W p q u v) : Peak (Function.swap W) q p v u := by
  refine ⟨e.right,e.left,fun y x hy hx => ?_⟩
  simp only [surplus,expectation_swap W,add_comm (relative y q),add_comm (relative v q)]
  exact e.best _ _ hx hy

omit [Nonempty Y] in
theorem surplus_line (W : X → Y → ℝ) (h : ∀ x, 0 < p x) (q : Y → ℝ)
    (hu : Law u) (v : Y → ℝ) :
    surplus W p q u v =
      transform p (field W v) - relative v q - relative u (tiltedLaw p (field W v)) := by
  rw [surplus,expectation_field]
  linarith only [transform_identity h (field W v) hu]

omit [Nonempty Y] in
theorem Peak.left_eq (e : Peak W p q u v) (h : ∀ x, 0 < p x) :
    u = tiltedLaw p (field W v) := by
  by_contra hn
  have ht := e.best _ v (tiltedLaw_law p (field W v)) e.right
  rw [surplus_line W h q (tiltedLaw_law _ _) v,relative_self,surplus_line W h q e.left v] at ht
  linarith only [ht,e.left.relative_pos (tiltedLaw_law _ _) (tiltedLaw_pos _ _) hn]

omit [Nonempty X] in
theorem Peak.right_eq (e : Peak W p q u v) (h : ∀ y, 0 < q y) :
    v = tiltedLaw q (field (Function.swap W) u) :=
  e.swap.left_eq h

end LogRank.Signal
