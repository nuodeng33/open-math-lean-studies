module

public import RankCompetition.TR05.JetTriangleWide
public import RankCompetition.TR05.JetTriangleRoute
public import RankCompetition.TR05.JetDuoShiftProduce

/-!
Large row sizes and the exact triangle boundary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo
variable (D : Sizes a b c q r x y s)

def Feasible (a b c r : ℕ) : Prop := Twin.Check.plain a b c r = true ∨ Allocated a b c r

include D

theorem Sizes.narrow {L : ℕ} (hq : 4 ≤ q) (hw : 3+L ≤ x)
    (hl : 2*L+2 ≤ q) (hn : a+b-2 < (L+1)*(q-2-L)) : Feasible a b c r :=
  Or.inr (Narrow.fill (L:=L) (q:=q)
    ⟨hq,D.lt.le,by have := D.first;omega,hl,hn,D.pos,D.budget,D.lo,D.hi⟩)

theorem Sizes.big (hq : 240 ≤ q) : Feasible a b c r := by
  by_cases h : q < 7*y
  · exact Or.inr (D.large_y hq h)
  by_cases hx : 7 ≤ x
  · have ha := D.first
    have hb := D.second
    have hxy := D.xy
    exact D.narrow (L:=4) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z,hz,hp⟩ := D.short hq (by omega) (by omega)
  exact D.route (by omega) hz hp

theorem Sizes.boundary (h : b+2=a+c) : Twin.Check.plain a b c r = true := by
  have ha := D.first
  have hb := D.second
  have hc := D.pos
  have ho := D.order
  have hl := D.lt
  have hr := D.rem
  have hm := D.spread
  have hi := D.large
  have hw := D.floor
  have ht : a < (q+1)*2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rwa [mul_assoc,show 2*b=a+b+c-2 by omega]
  have h₀ : x ≤ 1 := by omega
  have hx : 2*s ≤ c := by
    rw [ha,D.sum] at hm
    nlinarith only [hm,Nat.mul_le_mul_right c h₀]
  have hd := D.two
  have hh : q≤r/c := (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr D.lo
  have hh' : r/c=q := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<c)).mpr D.hi)) hh
  have hs : r%c=s := by
    have g := Nat.mod_add_div r c
    rw [hh'] at g
    have := D.sum
    omega
  have hrc : c<r := by have := (Nat.mul_le_mul_right c hi).trans D.lo;omega
  simp only [Twin.Check.plain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    hh',hs]
  rcases (show x=0 ∨ x=1 by omega) with h' | h'
  · exact ⟨⟨⟨by omega,hrc⟩,D.steady (e:=0) (f:=0) (z:=0)
      (by omega) (by omega) (by omega) (by omega) (by simp [Steady,hd h'];omega)⟩,.inl (hd h')⟩
  have he : x+y+2=c+2 := by omega
  have hy : x*y=y := by rw [h',one_mul]
  exact ⟨⟨⟨by omega,hrc⟩,D.steady (e:=0) (f:=0) he
      (by omega) (by omega) (by omega) (by simp [Steady];omega)⟩,
    .inr ⟨⟨D.steady (e:=0) (f:=1) he (by omega) (by omega) (by omega)
        (by simp [Steady];omega), D.steady (e:=1) (f:=0) he (by omega) (by omega) (by omega)
        (by simp [Steady];omega)⟩,.inl hx⟩⟩

end RankCompetition.TR05.Jet.Triangle
