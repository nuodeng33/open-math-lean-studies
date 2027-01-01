import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! The ordered critical values split into triples. -/

namespace NodeJump
abbrev Slot (A : Type*) := A × Fin 3
variable {A G : Type*} [DecidableEq A] [AddCommGroup G]

def unitAt (i : Slot A) (j : Slot A) : ℤ := if i = j then 1 else 0

def Block (w : Slot A → ℤ) : Prop := ∀ a i j, w (a,i) = w (a,j)

def Complete (b : (Slot A → ℤ) →+ G) : Prop :=
  ∀ w, b w = 0 ↔ Block w

omit [DecidableEq A] in
theorem torsionFree {b : (Slot A → ℤ) →+ G} (hb : Complete b)
    (x : Slot A → ℤ) (n : ℕ) (hn : n ≠ 0) (hz : n • b x = 0) : b x = 0 := by
  apply (hb x).mpr
  intro a i j
  have h := (hb (n • x)).mp (by rw [map_nsmul, hz]) a i j
  simp only [Pi.smul_apply, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) h

theorem miss (i j : Slot A) (a : A) :
    ∃ k, unitAt i (a,k) = 0 ∧ unitAt j (a,k) = 0 := by
  obtain ⟨k,hk,hj⟩ : ∃ k : Fin 3, i.2 ≠ k ∧ j.2 ≠ k := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  exact ⟨k, ite_eq_right (hk ∘ congrArg Prod.snd), ite_eq_right (hj ∘ congrArg Prod.snd)⟩

theorem unit_nonneg (i j : Slot A) : 0 ≤ unitAt i j := by
  unfold unitAt
  split <;> simp

theorem short_relation {x y z w : Slot A}
    (h : Block (unitAt x + unitAt y - (unitAt z + unitAt w))) :
    unitAt x + unitAt y = unitAt z + unitAt w := by
  funext i
  obtain ⟨a,t⟩ := i
  obtain ⟨j,hx,hy⟩ := miss x y a
  obtain ⟨k,hz,hw⟩ := miss z w a
  have e1 := h a t j
  have e2 := h a t k
  simp only [Pi.sub_apply, Pi.add_apply, hx, hy, hz, hw] at e1 e2 ⊢
  have fj := unit_nonneg z (a,j)
  have gj := unit_nonneg w (a,j)
  have fk := unit_nonneg x (a,k)
  have gk := unit_nonneg y (a,k)
  omega

theorem sidon {b : (Slot A → ℤ) →+ G} (hb : Complete b)
    {i j k l : Slot A} (hne : i ≠ j)
    (h : b (unitAt i) + b (unitAt l) = b (unitAt k) + b (unitAt j)) :
    i = k ∧ j = l := by
  have hk := short_relation ((hb (unitAt i + unitAt l - (unitAt k + unitAt j))).mp
    (by rw [map_sub, map_add, map_add, h, sub_self]))
  have hik : i = k := by
    by_contra h'
    have hi := congrFun hk i
    simp [unitAt, Ne.symm hne, Ne.symm h'] at hi
    split at hi <;> omega
  subst k
  have hu := congrFun (add_left_cancel hk) l
  by_cases hj : j = l
  · exact ⟨rfl,hj⟩
  simp [unitAt, hj] at hu

end NodeJump
