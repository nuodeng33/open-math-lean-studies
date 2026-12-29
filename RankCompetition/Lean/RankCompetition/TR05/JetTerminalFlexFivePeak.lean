module

public import RankCompetition.TR05.JetTerminalNetLast
public import RankCompetition.TR05.JetTerminalFlexFourMix

/-!
At the transition to three primaries only two consecutive row lengths occur.
The dimension inequality at C=4m+2 gives a simple exact signed difference.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

structure Peak (B C r : ℕ) where
  k : ℕ
  m : ℕ
  d : ℕ
  middle : B=m+k
  size : r+d=5*m
  digit : d<5
  length : m+2=3*k+d
  large : 2≤k
  right : 4*m+2≤C
  extra : 3≤k → d≤1 → 4*m+3≤C

theorem peak (hb : 5 ≤ B) (hr : C < r) (hd : r*(B+C+3) ≤ 5*B*C)
    (hl : 15*B-10 ≤ 4*r) (hu : 4*r < 15*B-5) : Nonempty (Peak B C r) := by
  have h : r*(B+3) ≤ (5*B-r)*C := by
    rw [show B+C+3=B+3+C by omega,mul_add] at hd
    rw [Nat.sub_mul]
    omega
  have hp : B+3 < 5*B-r := by
    have hh := h.trans_lt (Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < 5*B-r))
    rw [mul_comm (5*B-r)] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  let m := r+2-3*B
  let k := B-m
  let d := 4*r+10-15*B
  have a : B=m+k := by unfold k m; omega
  have b : r+d=5*m := by unfold m d; omega
  have c : d<5 := by unfold d; omega
  have e : m+2=3*k+d := by omega
  have f : 2≤k := by omega
  have ht : r*(B+3)+d*k+10 = (5*k+d)*(4*m+2)+5*k := by
    rw [a]
    nlinarith only [e,congrArg (m*·) e,congrArg (·*(m+k+3)) b]
  rw [show 5*B-r=5*k+d by omega] at h
  refine ⟨⟨k,m,d,a,b,c,e,f,?_,?_⟩⟩
  · have hm := Nat.mul_le_mul_right k (show d≤4 by omega)
    have he : (5*k+d)*(4*m+2) = (5*k+d)*(4*m+1)+(5*k+d) := Nat.mul_succ _ _
    exact Nat.lt_of_mul_lt_mul_left (by omega : (5*k+d)*(4*m+1) < (5*k+d)*C)
  · intro hk hd'
    have hm := Nat.mul_le_mul_right k hd'
    rw [one_mul] at hm
    exact Nat.lt_of_mul_lt_mul_left (by omega : (5*k+d)*(4*m+2) < (5*k+d)*C)

namespace Peak

def route (r : ℕ) := Last.network (by decide : 3 ≤ 5) r

theorem count (r : ℕ) : ∑ i, (route r).n i = r :=
  Duo.load_sum (by decide : 3 ≤ 5) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mp (by omega))

variable (P : Peak B C r)

theorem limits (i : Fin 5) :
    0 < (route r).n i ∧ (route r).n i < B ∧
    (route r).n i ≤ P.m ∧ P.m ≤ (route r).n i+1 ∧
    3*P.k ≤ (route r).n i+2 := by
  have h : 5*(route r).n i+Duo.residue r i = r+Duo.residue r ((route r).f i) :=
    Duo.step (by decide : 3 ≤ 5) (Nat.div_mul_le_self _ _)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mp (by omega)) i
  have hx (j : Fin 5) : Duo.residue r j < 5 := Nat.mod_lt _ (by decide)
  have h₁ := hx i
  have h₂ := hx ((route r).f i)
  have := P.size
  have := P.middle
  have := P.digit
  have := P.large
  have := P.length
  omega

theorem inputs (i : Fin 5) : (route r).inputs i = (route r).F i := by
  ext j
  simp only [Net.inputs, mem_filter, mem_univ, true_and]
  exact (Last.recv (by decide : 3 ≤ 5) r i j).symm

theorem slots (i : Fin 5) :
    (route r).n i+(route r).n ((route r).f i)+(route r).slots i = r := by
  rw [Net.slots, inputs]
  have ha : 3 ≤ 5 := by decide
  exact (Last.split_sum (route r) i (Duo.distinct ha i) (Last.own ha r i)
    (Last.other ha r i) (Last.keep ha r i) _).symm.trans (count r)

end Peak

end Five

end RankCompetition.TR05.Jet.Terminal
