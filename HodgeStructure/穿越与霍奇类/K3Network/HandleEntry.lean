import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.Basic

namespace Handle

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

structure Pair (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] where
  a : V →ₗ[K] V
  b : V →ₗ[K] V
  aa : ∀ x, a (a x) = x
  bb : ∀ x, b (b x) = x
  flip : ∀ x, a (b x) = -b (a x)

namespace Pair

variable (P : Pair K V)

def entry (i : Bool) : V →ₗ[K] V := if i then P.b else P.a

theorem inv (i : Bool) (x : V) : P.entry i (P.entry i x) = x := by
  cases i
  · exact P.aa x
  · exact P.bb x

theorem two {K : Type} [Field K] [Module K V] [NeZero (2:K)] (x : V) (h : x = -x) : x = 0 := by
  have he : (2:K) • x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  have hh := congrArg (fun y => (2:K)⁻¹ • y) he
  rwa [smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul, smul_zero] at hh

variable [NeZero (2:K)]

theorem no_pos {x : V} (h : ∀ i, P.entry i x = x) : x = 0 := by
  have ha : P.a x = x := h false
  have hb : P.b x = x := h true
  have he := P.flip x
  rw [hb,ha] at he
  rw [hb] at he
  exact two (K := K) x he

theorem no_neg {x : V} (h : ∀ i, P.entry i x = -x) : x = 0 := by
  have ha : P.a x = -x := h false
  have hb : P.b x = -x := h true
  have he := P.flip x
  rw [hb,ha,map_neg,map_neg,ha,hb,neg_neg] at he
  exact two (K := K) x he

end Pair

structure Entry (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] extends Pair K V where
  t : Bool → V
  localTest : ∀ i, ∃ w : V, t i = w - toPair.entry i w

namespace Entry

variable (P : Entry K V)

theorem minus (i : Bool) : P.entry i (P.t i) = -P.t i := by
  obtain ⟨w,hw⟩ := P.localTest i
  rw [hw, map_sub, P.inv, neg_sub]

def center : V :=
  P.t false + P.t true + P.a (P.t true) + P.b (P.t false)

theorem commutator :
    P.t false + P.a (P.t true) + P.a (P.b (P.t false)) +
        P.a (P.b (P.a (P.t true))) = P.center := by
  have ha : P.a (P.t false) = -P.t false := P.minus false
  have hb : P.b (P.t true) = -P.t true := P.minus true
  rw [P.flip,P.flip,ha,P.aa,map_neg,neg_neg,hb,neg_neg]
  unfold center
  abel

theorem doubled (i : Bool) :
    P.center - P.entry i P.center = P.t i + P.t i := by
  have ha : P.a (P.t false) = -P.t false := P.minus false
  have hb : P.b (P.t true) = -P.t true := P.minus true
  cases i
  · change P.center - P.a P.center = _
    unfold center
    rw [map_add,map_add,map_add,P.aa,P.flip,ha,map_neg,neg_neg]
    abel
  · change P.center - P.b P.center = _
    have hs : P.b (P.a (P.t true)) = P.a (P.t true) := by
      have hz := P.flip (P.t true)
      rw [hb,map_neg] at hz
      exact (neg_inj.mp hz).symm
    unfold center
    rw [map_add,map_add,map_add,P.bb,hb,hs]
    abel

variable [NeZero (2:K)]

theorem unique (x : V) (h : ∀ i, x - P.entry i x = P.t i + P.t i) :
    x = P.center := by
  apply sub_eq_zero.mp
  apply P.no_pos
  intro i
  rw [map_sub,← sub_eq_zero]
  have he := (h i).trans (P.doubled i).symm
  calc
    _ = (P.center - P.entry i P.center) - (x - P.entry i x) := by abel
    _ = 0 := sub_eq_zero.mpr he.symm

theorem realized (i : Bool) :
    (1/2:K) • P.center - P.entry i ((1/2:K) • P.center) = P.t i := by
  rw [map_smul, ← smul_sub, P.doubled]
  rw [← two_smul K, smul_smul, one_div, inv_mul_cancel₀ (NeZero.ne _), one_smul]

end Entry

end Handle
