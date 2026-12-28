import PrefixTwentyBox

noncomputable section
open Polynomial StructureCompetition.PrefixFamilies
namespace MF25.PrefixTwenty

structure Data where
  θ : Parameters
  W : P
  R : P

namespace Data
variable (s : Data)
def h := s.W.coeff 9
def z₀ := s.h - s.θ.u
def pole := (s.R.coeff 9 + s.W.coeff 7 + 2*(s.z₀-s.h/2)*s.W.coeff 8
        + s.h*((s.z₀-s.h)^2-s.W.coeff 8)-2*(s.θ.v*s.z₀+s.θ.w))/2
def delta := (s.W.coeff 8-s.h^2/4-s.θ.u*s.h-2*s.θ.v)/2
def z : Box 1 := (ind.add ((cn (s.z₀)).raise (e:=1) (by decide)))
def ybar : Box 2 := (((Box.scale (s.h/2) (ind.mul ind)).add ((Box.scale (s.W.coeff 8-s.h*s.θ.u-s.θ.v) ind).raise (e:=2) (by decide))).add ((cn (s.pole)).raise (e:=2) (by decide)))
def lbar : Box 2 := ((Box.scale (s.θ.u) (s.ybar)).add (((Box.scale (s.θ.v) (s.z)).add ((cn (s.θ.w)).raise (e:=1) (by decide))).mul ind))
def dlin : Box 1 := ((s.z).sub ((cn (s.h/2)).raise (e:=1) (by decide)))
def dbar : Box 3 := (((s.ybar).raise (e:=3) (by decide)).add (Box.scale (1/2) (ind.mul ((((s.z).sub ((cn (s.h)).raise (e:=1) (by decide))).mul ((s.z).sub ((cn (s.h)).raise (e:=1) (by decide)))).sub ((cn (s.W.coeff 8)).raise (e:=2) (by decide))))))
def extra (i : ℕ) : Box 1 := ((Box.scale (if i=3 then 1 else 0) (s.dlin)).add ((cn (if i=4 then 1/4 else 0)).raise (e:=1) (by decide)))
def Hbar (i : ℕ) : Box 3 := (((ind.mul (((Box.scale (2*s.W.coeff (i-1)) (s.dlin)).add ((cn ((s.R.coeff i + s.W.coeff (i-2)))).raise (e:=1) (by decide))).add (s.extra i))).raise (e:=3) (by decide)).add (Box.scale (2*s.W.coeff i) (s.dbar)))
def bbar : Box 4 := (Box.scale (1/2) (((ind.mul (s.Hbar 8)).sub ((s.ybar).mul (s.ybar))).sub (Box.scale (2) ((ind.mul (s.z)).mul (s.lbar)))))
def cbar : Box 5 := (Box.scale (1/2) ((((ind.mul (s.Hbar 7)).raise (e:=5) (by decide)).sub (Box.scale (2) ((s.z).mul (s.bbar)))).sub ((Box.scale (2) ((s.ybar).mul (s.lbar))).raise (e:=5) (by decide))))
def j3 : Box 9 := ((((ind.mul (ind.mul ind)).mul (s.Hbar 3)).raise (e:=9) (by decide)).sub (Box.scale (2) ((s.bbar).mul (s.cbar))))
def j4 : Box 8 := (((((ind.mul (ind.mul ind)).mul (s.Hbar 4)).raise (e:=8) (by decide)).sub ((s.bbar).mul (s.bbar))).sub (Box.scale (2) ((ind.mul (s.lbar)).mul (s.cbar))))
def j5 : Box 8 := (((((ind.mul (ind.mul ind)).mul (s.Hbar 5)).raise (e:=8) (by decide)).sub (Box.scale (2) ((ind.mul (s.ybar)).mul (s.cbar)))).sub ((Box.scale (2) ((ind.mul (s.bbar)).mul (s.lbar))).raise (e:=8) (by decide)))
def j6 : Box 8 := ((((((ind.mul (ind.mul ind)).mul (s.Hbar 6)).raise (e:=8) (by decide)).sub (Box.scale (2) (((ind.mul ind).mul (s.z)).mul (s.cbar)))).sub ((Box.scale (2) ((ind.mul (s.bbar)).mul (s.ybar))).raise (e:=8) (by decide))).sub ((((ind.mul ind).mul (s.lbar)).mul (s.lbar)).raise (e:=8) (by decide)))
def num : Box 9 := ((((s.j3).sub ((Box.scale (s.θ.u) (s.j4)).raise (e:=9) (by decide))).sub ((Box.scale (s.θ.v) (s.j5)).raise (e:=9) (by decide))).sub ((Box.scale (s.θ.w) (s.j6)).raise (e:=9) (by decide)))

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem head_num : s.num.hi=2*s.delta^2 := by
  simp only [z,ybar,lbar,dlin,dbar,extra,Hbar,bbar,cbar,j3,j4,j5,j6,num,Box.add,Box.sub,Box.mul,Box.scale,Box.raise,ind,cn,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_sub,delta]
  ring

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem pole_num : s.num.lo=(s.h/2-5*s.θ.u/4)*s.pole^4 := by
  simp only [z,ybar,lbar,dlin,dbar,extra,Hbar,bbar,cbar,j3,j4,j5,j6,num,Box.add,Box.sub,Box.mul,Box.scale,Box.raise,ind,cn,zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_sub,z₀]
  ring

theorem legal_root (hd : s.delta ≠ 0) (ha : s.h/2-5*s.θ.u/4 ≠ 0) (hp : s.pole ≠ 0) :
    ∃ x : ℝ, x ≠ 0 ∧ s.num.poly.eval x = 0 := by
  apply outside_pole
  · rw [head_num]; positivity
  rw [pole_num]
  exact mul_ne_zero ha (pow_ne_zero _ hp)

#print axioms legal_root
end Data
end MF25.PrefixTwenty
