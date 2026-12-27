module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! A polynomial-size family of children. Each key is an integer point
in a square. Distinct points coincide under at most one linear hash. -/

@[expose] public section
set_option autoImplicit false

namespace FixedXC.Power

variable {a m t r : ℕ}

/-- Evaluate an integer affine function at a nonnegative integer slope.
No modular arithmetic is involved. -/
def lineCode (i : Fin m) (x : Fin a × Fin a) : Fin (m*a) :=
  ⟨x.1.val + i.val*x.2.val, by
    calc
      _ < a + i.val*a := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul_left _ x.2.isLt.le)
      _ = (i.val+1)*a := by ring
      _ ≤ m*a := Nat.mul_le_mul_right a i.isLt⟩

private theorem collision_ordered {i j : Fin m} (hij : i < j) {x y : Fin a × Fin a}
    (hi : lineCode i x = lineCode i y) (hj : lineCode j x = lineCode j y) : x = y := by
  have hu : x.1.val + i.val*x.2.val = y.1.val + i.val*y.2.val := congrArg Fin.val hi
  have hv : x.1.val + j.val*x.2.val = y.1.val + j.val*y.2.val := congrArg Fin.val hj
  have eq : (j.val - i.val) * x.2.val = (j.val - i.val) * y.2.val := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hs := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (show i.val < j.val from hij)) eq
  rw [hs] at hu
  exact Prod.ext (Fin.ext (Nat.add_right_cancel hu)) (Fin.ext hs)

theorem line_collision {i j : Fin m} (hij : i ≠ j) {x y : Fin a × Fin a}
    (hi : lineCode i x = lineCode i y) (hj : lineCode j x = lineCode j y) : x = y := by
  rcases lt_or_gt_of_ne hij with lt | gt
  · exact collision_ordered lt hi hj
  · exact collision_ordered gt hj hi

/-- At most one bad slope per ordered pair excludes at most r² slopes. -/
theorem separates_lines (W : Fin t ↪ (Fin a × Fin a)) (S : Finset (Fin t)) (hs : S.card ≤ r) :
    ∃ i : Fin (r*r+1), Set.InjOn (lineCode i ∘ W) S := by
  classical
  have record (p : Fin t × Fin t) : ∃ i : Fin (r*r+1), ∀ j : Fin (r*r+1),
      lineCode j (W p.1) = lineCode j (W p.2) → p.1 ≠ p.2 → i = j := by
    by_cases h : ∃ i : Fin (r*r+1), lineCode i (W p.1) = lineCode i (W p.2)
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ hj hd => by_contra fun he => hd (W.injective (line_collision he hi hj))⟩
    · exact ⟨0,fun j hj _ => (h ⟨j,hj⟩).elim⟩
  choose j hj using record
  let T := (S ×ˢ S).image j
  have hT : T.card ≤ r*r := Finset.card_image_le.trans
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul hs hs))
  have free : ∃ i, i ∉ T := by
    by_contra! hall
    have hs' : Finset.univ ⊆ T := fun x _ => hall x
    have hc := (Finset.card_le_card hs').trans hT
    rw [Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨i,hi⟩ := free
  refine ⟨i,fun x hx y hy hxy => ?_⟩
  by_contra hne
  exact hi (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hj _ i hxy hne⟩)

/-- The selected number of children is polynomial in the rank cap. -/
def lineArity (r : ℕ) := (8 * (r*r+1)^2 * (r*r))^2

theorem hash_linear (r : ℕ) (hr : 0 < r) :
    ∃ m z : ℕ, 0 < lineArity r ∧ 0 < m ∧ 0 < z ∧ 8 * (m*z*(r*r)) ≤ lineArity r ∧
      ∃ h : Fin m → Fin (lineArity r) → Fin z,
        ∀ S : Finset (Fin (lineArity r)), S.card ≤ r → ∃ i, Set.InjOn (h i) S := by
  let m := r*r+1
  let a := 8 * m^2 * (r*r)
  have hm : 0 < m := Nat.succ_pos _
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) (Nat.mul_pos hr hr)
  have eq : lineArity r = a*a := pow_two _
  let W : Fin (lineArity r) ↪ (Fin a × Fin a) :=
    (Fin.castLEEmb eq.le).trans finProdFinEquiv.symm.toEmbedding
  refine ⟨m,m*a,eq.symm ▸ Nat.mul_pos ha ha,hm,Nat.mul_pos hm ha,?_,
    fun i => lineCode i ∘ W,fun S hs => separates_lines W S hs⟩
  rw [eq]
  exact le_of_eq (by unfold a; ring)

end FixedXC.Power
