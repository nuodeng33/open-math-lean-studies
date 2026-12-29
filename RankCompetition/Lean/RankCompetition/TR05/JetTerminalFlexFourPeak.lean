module

public import RankCompetition.TR05.JetTerminalFlexFourMix
public import RankCompetition.TR05.JetTerminalNetLast

/-!
The transition to two primaries. Here d counts the shorter rows. At the
integer C=3m+1 the dimension inequality fails by exactly (4-d)(k-1).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

structure Peak (B C r : ℕ) where
  k : ℕ
  m : ℕ
  d : ℕ
  middle : B=m+k
  size : r+d=4*m
  digit : d<4
  length : m+1=2*k+d
  large : 2≤k
  right : 3*m+2≤C

theorem peak (hb : 4 ≤ B) (hr : C < r) (hd : r*(B+C+2) ≤ 4*B*C)
    (hl : 8*B-4 ≤ 3*r) (hu : 3*r < 8*B) : Nonempty (Peak B C r) := by
  have h : r*(B+2) ≤ (4*B-r)*C := by
    rw [show B+C+2=B+2+C by omega,mul_add] at hd
    rw [Nat.sub_mul]
    omega
  have hp : B+2 < 4*B-r := by
    have hh := h.trans_lt (Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < 4*B-r))
    rw [mul_comm (4*B-r)] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  let m := r+1-2*B
  let k := B-m
  let d := 3*r+4-8*B
  have a : B=m+k := by unfold k m; omega
  have b : r+d=4*m := by unfold m d; omega
  have c : d<4 := by unfold d; omega
  have e : m+1=2*k+d := by omega
  have f : 2≤k := by omega
  have ht : (4*k+d)*(3*m+1) < r*(B+2) := by
    have h₁ := Nat.mul_lt_mul_of_pos_right c (by omega : 0 < k-1)
    have h₂ : k-1+1=k := by omega
    rw [a]
    nlinarith only [h₁,h₂,congrArg (d*·) h₂,e,congrArg (m*·) e,
      congrArg (·*(m+k+2)) b]
  rw [show 4*B-r=4*k+d by omega] at h
  exact ⟨⟨k,m,d,a,b,c,e,f,Nat.lt_of_mul_lt_mul_left (ht.trans_le h)⟩⟩

namespace Peak

def route (r : ℕ) := Last.network (by decide : 3 ≤ 4) r

theorem count (r : ℕ) : ∑ i, (route r).n i = r :=
  Duo.load_sum (by decide : 3 ≤ 4) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp (by omega))

variable (P : Peak B C r)

theorem limits (i : Fin 4) :
    0 < (route r).n i ∧ (route r).n i < B ∧
    (route r).n i ≤ P.m ∧ P.m ≤ (route r).n i+1 ∧
    2*P.k ≤ (route r).n i+1 := by
  have h : 4*(route r).n i+Duo.residue r i = r+Duo.residue r ((route r).f i) :=
    Duo.step (by decide : 3 ≤ 4) (Nat.div_mul_le_self _ _)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp (by omega)) i
  have hx (j : Fin 4) : Duo.residue r j < 4 := Nat.mod_lt _ (by decide)
  have h₁ := hx i
  have h₂ := hx ((route r).f i)
  have := P.size
  have := P.middle
  have := P.digit
  have := P.large
  have := P.length
  omega

theorem inputs (i : Fin 4) : (route r).inputs i = (route r).F i := by
  ext j
  simp only [Net.inputs, mem_filter, mem_univ, true_and]
  exact (Last.recv (by decide : 3 ≤ 4) r i j).symm

theorem slots (i : Fin 4) :
    (route r).n i+(route r).n ((route r).f i)+(route r).slots i = r := by
  rw [Net.slots, inputs]
  have ha : 3 ≤ 4 := by decide
  exact (Last.split_sum (route r) i (Duo.distinct ha i) (Last.own ha r i)
    (Last.other ha r i) (Last.keep ha r i) _).symm.trans (count r)

end Peak

end Four

end RankCompetition.TR05.Jet.Terminal
