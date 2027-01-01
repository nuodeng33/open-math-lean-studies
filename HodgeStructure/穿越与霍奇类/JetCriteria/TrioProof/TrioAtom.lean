import TrioReduce
import Mathlib.Tactic.FinCases
namespace TrioAtom
open TrioCore

def coord (v : Row) (i : Fin 4) : ℤ :=
    if i=0 then v.a else if i=1 then v.b else if i=2 then v.c else v.e
def wt (d : ℤ) (i : Fin 4) := (d+(i.val:ℤ))^2
def piece (x y : ℤ) := (0 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ 0)
def atom (d : ℤ) (v : Row) : Prop :=
  relation d v ∧ v ≠ basic 0 ∧
  ∀ w : Row, relation d w → (∀ i, piece (coord w i) (coord v i)) →
    w = basic 0 ∨ w=v

def pair (d : ℤ) : Row := ⟨(d+1)^2,-d^2,0,0⟩

theorem factors {d : ℤ} (hd : 3 ≤ d) {x y : ℤ}
    (h : x*d^2+y*(d+1)^2=0) (b : 0 ≤ x ∧ x ≤ (d+1)^2) :
    (x=0 ∧ y=0) ∨ (x=(d+1)^2 ∧ y = -d^2) := by
  let a := (1-2*d)*x-(2*d+3)*y
  have hx : x=a*(d+1)^2 := by
    unfold a
    linarith only [congrArg (fun z => (2*d+3)*z) h]
  have hy : y=a*(-d^2) := by
    unfold a
    linarith only [congrArg (fun z => (1-2*d)*z) h]
  have hp : 0 < (d+1)^2 := by nlinarith
  have h0 : 0 ≤ a := le_of_mul_le_mul_right (by rw [zero_mul,←hx];exact b.1) hp
  have h1 : a ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul,←hx];exact b.2) hp
  rcases show a=0 ∨ a=1 by omega with h|h
  · left
    rw [hx,hy,h,zero_mul,zero_mul]
    exact ⟨rfl,rfl⟩
  · right
    rw [hx,hy,h,one_mul,one_mul]
    exact ⟨rfl,rfl⟩

theorem primitive {d : ℤ} (hd : 3 ≤ d) : atom d (pair d) := by
  have hp : 0 < (d+1)^2 := by nlinarith
  constructor
  · simp only [relation,balance,pair]
    ring
  constructor
  · intro h
    have h1 := congrArg Row.a h
    simp only [pair,basic] at h1
    omega
  intro w hw sub
  have a := sub 0
  have c := sub 2
  have e := sub 3
  simp [piece,pair,coord] at a c e
  have hc : w.c = 0 := by omega
  have he : w.e = 0 := by omega
  simp only [relation,balance,hc,he,zero_mul,add_zero] at hw
  obtain h|h := factors hd hw (by omega)
  · left
    unfold basic
    rw [←h.1, show -3*w.a=w.b by omega,show 3*w.a=w.c by omega,
      show -w.a=w.e by omega]
  · right
    simp only [pair,←h.1,←h.2,←hc]
    rw [show w.c=w.e by omega] -- equality with zero coordinates
    cases w
    simp_all

end TrioAtom
