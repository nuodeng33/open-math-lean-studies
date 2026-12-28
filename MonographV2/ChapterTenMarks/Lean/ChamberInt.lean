import ChamberBox
namespace Perturbed.Chamber
open Perturbed.Interval
structure ZBall where
  c : ℤ
  r : ℤ
namespace ZBall
def box (u : ZBall) : Ball := ⟨u.c,u.r⟩
def add (u v : ZBall) : ZBall := ⟨u.c+v.c,u.r+v.r⟩
def sub (u v : ZBall) : ZBall := ⟨u.c-v.c,u.r+v.r⟩
def mul (u v : ZBall) : ZBall := ⟨u.c*v.c,u.r*v.r+u.r*|v.c|+|u.c| *v.r⟩
theorem ba (u v : ZBall) : (u.add v).box=u.box.add v.box := by cases u;cases v; simp [add,box,Ball.add]
theorem bs (u v : ZBall) : (u.sub v).box=u.box.sub v.box := by cases u;cases v; simp [sub,box,Ball.sub,Ball.add,Ball.neg,sub_eq_add_neg]
theorem bm (u v : ZBall) : (u.mul v).box=u.box.mul v.box := by cases u;cases v; simp [mul,box,Ball.mul]
def minor (a b c : Fin 3 → ZBall) : ZBall :=
 (((a 0).mul (((b 1).mul (c 2)).sub ((b 2).mul (c 1)))).sub
 ((a 1).mul (((b 0).mul (c 2)).sub ((b 2).mul (c 0))))).add
 ((a 2).mul (((b 0).mul (c 1)).sub ((b 1).mul (c 0))))
theorem bminor (a b c:Fin 3→ZBall) :
  (minor a b c).box=minorB (fun i => (a i).box) (fun i => (b i).box) (fun i => (c i).box) := by
  simp only [minor,minorB,ba,bs,bm]
theorem excludes_zero {u:ZBall} {x:ℝ} (h:u.box.holds x) (hq:u.r < |u.c|) : x≠0 := by
  rintro rfl
  have hh : |(u.c:ℝ)| ≤ (u.r:ℝ) := by simpa [Ball.holds,box] using h
  have h2 : (u.r:ℝ) < |(u.c:ℝ)| := by exact_mod_cast hq
  exact (not_lt_of_ge hh) h2
end ZBall
def zr (t:Fin 35) (q:Fin 3) : ZBall := ⟨center t q,rad⟩
def three (a b c:Fin 35) : ZBall := ZBall.minor (zr a) (zr b) (zr c)
def eligible (a b c : Fin 35) : Bool :=
  5 ≤ ((triples.getD a.val [] ++ triples.getD b.val [] ++ triples.getD c.val []).eraseDups).length
def test (a b c : Fin 35) : Bool := decide ((three a b c).r < |(three a b c).c|)
end Perturbed.Chamber
