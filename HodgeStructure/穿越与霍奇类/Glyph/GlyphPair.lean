import GlyphLayout
import Mathlib.Data.Fintype.BigOperators

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
def PairPossible (a b p q : ℤ) :=
  ∃ t : Bool → ℤ, t ≠ 0 ∧ dot (gap (fun i => if i then a else b)) t = 0 ∧
    ∃ u, Fits (fun i => if i then a else b) (fun i => if i then p else q)
        t (p+q) u


theorem pairTest {a b p q : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PairPossible a b p q ↔
      ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (4*a-2)*x+(4*b-2)*y = 0 ∧
        (12*a-2)*|x| ≤ p ∧ (12*b-2)*|y| ≤ q := by
  let m (i : Bool) := if i then a else b
  let k (i : Bool) := if i then p else q
  have hm : ∀ i, 1 ≤ m i := by intro i; cases i <;> assumption
  constructor
  · rintro ⟨t,hn,he,u,hu⟩
    obtain ⟨h,_,_⟩ := costBounds hm (k:=k) hu
    refine ⟨t true,t false,?_,?_,h true,h false⟩
    · by_contra! hx
      exact hn (funext fun i => by cases i; exact hx.2; exact hx.1)
    · simpa [dot, gap,Fintype.sum_bool] using he
  · rintro ⟨x,y,hn,he,hx,hy⟩
    let t (i : Bool) := if i then x else y
    have h (i : Bool) : slots m i * |t i| ≤ k i := by
      cases i
      · exact hy
      · exact hx
    have hc : cost (slots m) t ≤ p+q := by
      unfold cost
      rw [Fintype.sum_bool]
      exact add_le_add (h true) (h false)
    refine ⟨t,?_,?_,(profileIff hm k t (p+q)).mpr
      ⟨h,hc,by rw [Fintype.sum_bool,show k true = p from rfl,show k false = q from rfl];linarith⟩⟩
    · intro hz
      exact hn.elim (fun h => h (congrFun hz true)) (fun h => h (congrFun hz false))
    · simpa [t,dot,gap,Fintype.sum_bool] using he

theorem twoK3 (p q : ℤ) :
    PairPossible 1 1 p q ↔ 10 ≤ p ∧ 10 ≤ q := by
  rw [pairTest (by decide) (by decide)]
  constructor
  · rintro ⟨x,y,h,he,hx,hy⟩
    have := le_abs_self x
    have h1 := neg_le_abs x
    have h2 := le_abs_self y
    have h3 := neg_le_abs y
    omega
  · intro h
    exact ⟨1,-1,by omega,by decide,by rw [abs_of_pos (by decide)]; omega,by rw [abs_of_neg (by decide)]; omega⟩

theorem unequalPair (p q : ℤ) :
    PairPossible 1 2 p q ↔ 30 ≤ p ∧ 22 ≤ q := by
  rw [pairTest (by decide) (by decide)]
  constructor
  · rintro ⟨x,y,h,he,hx,hy⟩
    have := le_abs_self x
    have h1 := neg_le_abs x
    have h2 := le_abs_self y
    have h3 := neg_le_abs y
    omega
  · intro h
    exact ⟨3,-1,by omega,by decide,by rw [abs_of_pos (by decide)]; omega,by rw [abs_of_neg (by decide)]; omega⟩

end
end FiniteHodge
