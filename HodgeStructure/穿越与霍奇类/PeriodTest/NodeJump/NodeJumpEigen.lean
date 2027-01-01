import NodeJumpTriple
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-! Ordered differences separate non-diagonal eigenspaces. -/

namespace NodeJump
variable {A G K : Type*} [DecidableEq A] [AddCommGroup G] [Field K]

def Faithful (ρ : G → K) : Prop :=
  (∀ x, ρ x ≠ 0) ∧ (∀ x y, ρ (x+y) = ρ x * ρ y) ∧ Function.Injective ρ

def ratio (b : (Slot A → ℤ) →+ G) (ρ : G → K) (p : Slot A × Slot A) : K :=
  ρ (b (unitAt p.1)) / ρ (b (unitAt p.2))

theorem pair_sep {b : (Slot A → ℤ) →+ G} {ρ : G → K}
    (hb : Complete b) (hr : Faithful ρ)
    {p q : Slot A × Slot A} (h : p.1 ≠ p.2) (he : ratio b ρ p = ratio b ρ q) : p = q := by
  unfold ratio at he
  have he' := (div_eq_div_iff (hr.1 _) (hr.1 _)).mp he
  have ha := hr.2.2 (show ρ (b (unitAt p.1) + b (unitAt q.2)) =
      ρ (b (unitAt q.1) + b (unitAt p.2)) by
    rw [hr.2.1, hr.2.1]
    exact he')
  exact Prod.ext (sidon hb h ha).1 (sidon hb h ha).2

abbrev Tables (I K : Type*) := (I × I) → K

variable {I : Type*} [DecidableEq I]

def elt (i j : I) : Tables I K := fun p => if p = (i,j) then 1 else 0

def Lin (L : Set (Tables I K)) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, ∀ a : K, (fun p => x p - a * y p) ∈ L) ∧
  (∀ x ∈ L, ∀ a : K, (fun p => a * x p) ∈ L)

def Stable (L : Set (Tables I K)) (v : Tables I K) : Prop :=
  ∀ x ∈ L, (fun p => v p * x p) ∈ L

omit [DecidableEq I] in
theorem kill {L : Set (Tables I K)} {v : Tables I K}
    (hL : Lin L) (hv : Stable L v)
    {p : I × I} (sep : ∀ q, v p = v q → p = q)
    (hx : ∃ x ∈ L, x p ≠ 0) (s : Finset (I × I)) :
    ∃ x ∈ L, x p ≠ 0 ∧ ∀ q ∈ s, p ≠ q → x q = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hxl,hxp⟩ := hx
    exact ⟨x,hxl,hxp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x,hxl,hxp,hzero⟩ := ih
    by_cases ha : p = a
    · refine ⟨x,hxl,hxp,?_⟩
      intro q hq hn
      rcases Finset.mem_insert.mp hq with rfl | hm
      · exact False.elim (hn ha)
      exact hzero _ hm hn
    have hne : v p ≠ v a := fun h => ha (sep _ h)
    refine ⟨_,hL.1 _ (hv x hxl) _ hxl (v a), ?_, ?_⟩
    · rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hxp
    · intro q hq hn
      rcases Finset.mem_insert.mp hq with rfl | hm
      · exact sub_self _
      simp [hzero _ hm hn]

theorem isolate [Fintype A] {b : (Slot A → ℤ) →+ G} {ρ : G → K}
    (hb : Complete b) (hr : Faithful ρ)
    {L : Set (Tables (Slot A) K)} (hl : Lin L) (hv : Stable L (ratio b ρ))
    {i j : Slot A} (hne : i ≠ j) (hx : ∃ x ∈ L, x (i,j) ≠ 0) :
    elt i j ∈ L := by
  obtain ⟨x,hxl,hxp,hz⟩ := kill hl hv (p := (i,j))
    (fun _ he => pair_sep hb hr hne he) hx Finset.univ
  have h : elt i j = fun p => (x (i,j))⁻¹ * x p := by
    funext p
    by_cases hp : p = (i,j)
    · simp [elt,hp,hxp]
    simp [elt,hp,hz p (Finset.mem_univ _) (Ne.symm hp)]
  rw [h]
  exact hl.2 _ hxl _

end NodeJump
