import KSFinalQuarticFrame

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def join (a b c e : QMat) : M ℝ :=
  base ℝ a + s • base ℝ b + t • base ℝ c + (s*t) • base ℝ e

theorem join_times (a b c f m n u v : QMat) :
    join a b c f * join m n u v =
      join (a*m+(2:ℚ) • (b*n)+(3:ℚ) • (c*u)+(6:ℚ) • (f*v))
        (a*n+b*m+(3:ℚ) • (c*v+f*u))
        (a*u+c*m+(2:ℚ) • (b*v+f*n))
        (a*v+f*m+(b*u+c*n)) := by
  have hs : s*s=2 := by rw [← pow_two,s_sq]
  have ht : t*t=3 := by rw [← pow_two,t_sq]
  have h1 : s*(s*t) = 2*t := by rw [← mul_assoc,hs]
  have h2 : (s*t)*s = 2*t := (mul_comm _ _).trans h1
  have h3 : (s*t)*t = 3*s := by rw [mul_assoc,ht,mul_comm]
  have h4 : t*(s*t) = 3*s := (mul_comm _ _).trans h3
  have h5 : (s*t)*(s*t)=6 := by rw [← pow_two,mul_pow,s_sq,t_sq];norm_num
  simp only [join,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul,
    map_add,map_mul,change_smul,map_ofNat,hs,ht,h1,h2,h3,h4,h5]
  module

theorem first_join (q r : ℚ) (x y z w : QMat) :
    firstPart q r x y z w = join (q • x) (r • y) (r • z) (r • w) := by
  have hh (a : ℚ) : Rat.castHom ℝ a = (a:ℝ) := rfl
  simp only [firstPart,join,change_smul,hh]
  module

variable (p : Parameters d)
def smallPart :=
  (2*p.b*p.e) • (U d 0 * V d 0) + (3*p.b*p.e) • (U d 1 * V d 1)
    + (6*p.b*p.e) • (U d 2 * V d 2)
def constantPart := (p.a*p.c) • P d + smallPart p
def moving (i : Fin 3) :=
  (p.b*p.c) • (U d i * posB d) + (p.a*p.e) • (posA d * V d i)
def sidePart {d : ℚ} (i j : Fin 3) := U d i * V d j + U d j * V d i
def C1 := moving p 0 + (3*p.b*p.e) • sidePart (d:=d) 1 2
def C2 := moving p 1 + (2*p.b*p.e) • sidePart (d:=d) 0 2
def C3 := moving p 2 + (p.b*p.e) • sidePart (d:=d) 0 1

theorem frame_expand :
    periodV ℝ d (X p) (Y p) = join (constantPart p) (C1 p) (C2 p) (C3 p) := by
  rw [periodV,KSClifford.System.rotation,first_expand,second_expand,first_join,first_join,
    join_times]
  simp only [constantPart,smallPart,P,moving,C1,C2,C3,sidePart,smul_mul_assoc,mul_smul_comm]
  congr 1 <;> module

end Quartic
end
end KSFinal
