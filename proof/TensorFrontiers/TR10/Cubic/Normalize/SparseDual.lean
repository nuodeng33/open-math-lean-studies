module

public import TensorFrontiers.TR10.Cubic.Normalize.Tree

/-!
# From certified sparse reduction to exactness of the dual complex

The input graph represents each unoriented panel by one directed edge.
The wheel lists use signs to recover the desired orientations. The map from
a list to a genuine edge wheel is explicit and independent of coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    [Fintype α] [DecidableEq α] {p : κ → α → ℂ}

structure Realizes (G : Graph κ δ γ) (p : κ → α → ℂ) : Prop where
  sound : ∀ e, Panel p (G.ends e).1 (G.ends e).2
  covers : ∀ u v, Panel p u v → ∃ e, G.ends e = (u,v) ∨ G.ends e = (v,u)
  wheels : ∀ r, ∃ (i j : α) (W : Wheel p i j)
    (l : Fin (G.wheel r).length ≃ ↥(edge p i j)),
      ∀ t, dir G ((G.wheel r).get t) = ((l t).val, (W.prev (l t)).val)

variable {G : Graph κ δ γ} {C : Plan κ δ γ}

def rest (C : Plan κ δ γ) (b : κ → κ → ℂ) (x y : κ) : ℂ :=
  b x y - (potential C b x - potential C b y)

omit [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ] in
theorem eval_directed (G : Graph κ δ γ) (C : Plan κ δ γ) (b : κ → κ → ℂ)
    (ha : ∀ e, b (G.ends e).1 (G.ends e).2 + b (G.ends e).2 (G.ends e).1 = 0)
    (L : List (Bool × δ)) :
    eval (residual G C b) (L.map signed) =
    ∑ t : Fin L.length, rest C b (dir G (L.get t)).1 (dir G (L.get t)).2 := by
  have one (x : Bool × δ) : ((signed x).1 : ℂ) * residual G C b (signed x).2 =
      rest C b (dir G x).1 (dir G x).2 := by
    rcases x with ⟨s,e⟩
    cases s
    · simp [signed, residual, rest, dir]
    have he := eq_neg_of_add_eq_zero_left (ha e)
    simp only [signed, dir, ite_true, Int.cast_neg, Int.cast_one, neg_one_mul, residual, rest,
      Prod.fst_swap, Prod.snd_swap]
    rw [he]
    abel
  have hh : eval (residual G C b) (L.map signed) =
      (L.map fun x => rest C b (dir G x).1 (dir G x).2).sum := by
    unfold eval
    rw [List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun x _ => one x
  rw [hh, ← List.sum_ofFn]
  conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
  rfl

omit [DecidableEq κ] [Fintype δ] [DecidableEq δ] in
theorem wheel_zero (hG : Realizes G p) (C : Plan κ δ γ) {b : κ → κ → ℂ}
    (ha : ∀ e, b (G.ends e).1 (G.ends e).2 + b (G.ends e).2 (G.ends e).1 = 0)
    (hw : ∀ i j (W : Wheel p i j), ∑ t : ↥(edge p i j), b t (W.prev t) = 0)
    (r : γ) : eval (residual G C b) (row G r) = 0 := by
  obtain ⟨i,j,W,l,hl⟩ := hG.wheels r
  rw [row, eval_directed G C b ha]
  simp_rw [hl]
  rw [Equiv.sum_comp l (fun t => rest C b t.val (W.prev t))]
  simp only [rest, Finset.sum_sub_distrib, hw i j W,
    Equiv.sum_comp W.prev (fun t => potential C b t.val), sub_self]

theorem dual_exact (hG : Realizes G p) (hc : check G C = true) : DualExact p := by
  intro b hb hw
  have ha := fun e => hb _ _ (hG.sound e)
  have hz := all_zero G C hc ha (wheel_zero hG C ha hw)
  refine ⟨potential C b, ?_⟩
  intro u v hp
  obtain ⟨e, he⟩ := hG.covers u v hp
  have h := hz e
  unfold residual at h
  rcases he with he|he
  · rw [he] at h
    exact sub_eq_zero.mp h
  rw [he] at h
  exact (eq_neg_of_add_eq_zero_left (hb u v hp)).trans (by rw [sub_eq_zero.mp h, neg_sub])

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
