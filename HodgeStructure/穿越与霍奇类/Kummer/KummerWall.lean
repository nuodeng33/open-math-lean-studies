import KummerSupport
import Mathlib.Data.Fintype.Card

namespace CurveLift

/-- Projection of a putative equal-slope rank-one constituent.
The lower estimate in the negative component and the even overlattice
condition are geometric inputs. -/
structure Test where
  a : ℤ
  u : ℤ
  z : ℤ
  r : ℤ
  s : ℤ
  d : ℤ
  relation : d = -14*a+u+3*z+3*(r-s)
  lo : -1 ≤ d
  hi : d ≤ 2

def Test.Q (w : Test) := cost w.a w.u w.z w.r w.s w.d
def Test.dir (w : Test) : Fin 3 := if w.z = 0 then 0 else if w.r = 0 then 1 else 2
def Test.Short (w : Test) : Prop :=
  0 < w.Q ∧ w.Q ≤ 16 ∧ ∃ n : ℤ, w.Q + 24 = 16*n

theorem shortRoots (w : Test) (h : w.Short) :
    w.d = 0 ∧ w.a = 0 ∧ w.u = 0 ∧ w.s = w.r + w.z ∧
    ((w.z = 0 ∧ (w.r = 1 ∨ w.r = -1)) ∨ (w.r = 0 ∧ (w.z = 1 ∨ w.z = -1)) ∨
    (w.r = -w.z ∧ (w.z = 1 ∨ w.z = -1))) := by
  obtain ⟨a,b,n,hn⟩ := h
  have k : w.Q ≤ 8 := by omega
  obtain ⟨x,y,z,t,q⟩ := findAxis _ _ _ _ _ _ w.relation w.lo w.hi a k
  exact ⟨x,y,z,t,sixVectors _ _ q⟩

theorem sameDir (w v : Test) (hw : w.Short) (hv : v.Short) (hd : w.dir = v.dir) :
    (w.r = v.r ∧ w.z = v.z) ∨ (w.r = -v.r ∧ w.z = -v.z) := by
  have h := (shortRoots w hw).2.2.2.2
  have g := (shortRoots v hv).2.2.2.2
  unfold Test.dir at hd
  split_ifs at hd <;> omega

/-- Each unoriented root excludes at most one of four different classes. -/
theorem avoidOne (wall : Fin 4 → Test → Prop)
    (short : ∀ i w, wall i w → w.Short)
    (glue : ∀ i j w v, wall i w → wall j v →
      (w.r = v.r ∧ w.z = v.z) ∨ (w.r = -v.r ∧ w.z = -v.z) → i = j) :
    ∃ i, ∀ w, ¬ wall i w := by
  by_contra! h
  choose f hf using h
  have hfi : Function.Injective (fun i => (f i).dir) := by
    intro i j hij
    exact glue _ _ _ _ (hf i) (hf j)
      (sameDir _ _ (short _ _ (hf i)) (short _ _ (hf j)) hij)
  have hh := Fintype.card_le_of_injective _ hfi
  norm_num at hh

end CurveLift
