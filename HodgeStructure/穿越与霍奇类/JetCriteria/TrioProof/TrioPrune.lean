import TrioBox
import Mathlib.Data.Fintype.Basic
namespace TrioPrune
open TrioCore TrioAtom TrioBox

def put (i : Fin 4) (z : ℤ) : Row :=
  ⟨if i=0 then z else 0,if i=1 then z else 0,if i=2 then z else 0,if i=3 then z else 0⟩

theorem evalPut (i j : Fin 4) (z : ℤ) :
    coord (put i z) j = if i=j then z else 0 := by
  fin_cases i <;> fin_cases j <;> simp [put,coord]

theorem balPut (d : ℤ) (i : Fin 4) (z : ℤ) :
    balance d (put i z)=z*wt d i := by
  fin_cases i <;> simp [put,balance,wt]

theorem evalPlus (u v : Row) (j : Fin 4) : coord (plus u v) j = coord u j + coord v j := by
  fin_cases j <;> simp [plus,coord]

theorem evalNegative (u : Row) (j : Fin 4) : coord (times (-1) u) j = -coord u j := by
  fin_cases j <;> simp [times,coord]

theorem largeSigns {d : ℤ} (hd : 3 ≤ d) (v : Row)
    (h : relation d v) (hb : ¬small (48*d^2) v) :
    ∃ i j : Fin 4, 4*d^2 < coord v i ∧ coord v j < -(4*d^2) := by
  have pos : ¬∀ i, coord v i ≤ 4*d^2 := fun hu => hb (upperBox hd v h hu)
  have neg : ¬∀ j, coord (times (-1) v) j ≤ 4*d^2 := by
    intro hh
    have hx := upperBox hd _ (TrioSpan.relTimes (-1) h) hh
    simp only [small,times,neg_one_mul,abs_neg] at hx
    exact hb hx
  obtain ⟨i,hi⟩ := not_forall.mp pos
  obtain ⟨j,hj⟩ := not_forall.mp neg
  rw [evalNegative] at hj
  exact ⟨i,j,by omega,by omega⟩

theorem prune {d : ℤ} (hd : 3 ≤ d) {v : Row}
    (h : atom d v) : small (48*d^2) v := by
  by_contra hb
  obtain ⟨i,j,hi,hj⟩ := largeSigns hd v h.1 hb
  have ne : j ≠ i := by intro eq;rw [eq] at hj;have := sq_nonneg d;omega
  obtain ⟨li,ui⟩ := wtBound hd i
  obtain ⟨lj,uj⟩ := wtBound hd j
  let w := plus (put i (wt d j)) (put j (-wt d i))
  have hw : relation d w := by
    unfold relation w
    rw [show ∀ r s, balance d (plus r s) = balance d r+balance d s by
          intro r s;simp only [balance,plus];ring,balPut,balPut]
    ring
  have pw : ∀ l, piece (coord w l) (coord v l) := by
    intro l
    simp only [w,evalPlus,evalPut,piece]
    by_cases hl : i=l
    · subst l
      simp [ne]
      omega
    · by_cases jl : j=l
      · subst l
        simp [hl]
        omega
      · simp [hl,jl]
        omega
  have wi : coord w i=wt d j := by
    simp [w,evalPlus,evalPut,ne]
  have z : coord (basic 0) i = 0 := by fin_cases i <;> simp [basic,coord]
  rcases h.2.2 w hw pw with e|e <;> rw [e] at wi <;> omega

theorem bounded {d : ℤ} (hd : 3 ≤ d) {v : Row} (h : atom d v) :
    cost d v ≤ 2304*d^4 := by
  have := TrioCost.upper hd (prune hd h)
  linarith only [this]

end TrioPrune
