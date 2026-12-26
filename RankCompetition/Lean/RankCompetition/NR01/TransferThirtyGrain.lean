module

public import RankCompetition.NR01.TransferThirtyRoot

/-! Transport integer polynomial identities for the scaled
slack entries to computations in a finite ring. -/

@[expose] public section
set_option autoImplicit false
open Polynomial
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

def grain (t : Site) : ℕ :=
  (residue 1 + residue 119 + 420*(residue (2*t.val+59) + residue (120-(2*t.val+59)))) % 421

noncomputable section

def Reduces (x : ℝ) (a : ZMod 421) :=
  ∃ P : ℤ[X], aeval (Gon.spin 60) P = (x:ℂ) ∧ aeval (34:ZMod 421) P = a

variable {x y : ℝ} {a b : ZMod 421}

lemma Reduces.mul (h : Reduces x a) (g : Reduces y b) : Reduces (x*y) (a*b) := by
  obtain ⟨P,hp,hq⟩ := h
  obtain ⟨Q,hp',hq'⟩ := g
  exact ⟨P*Q,by rw [map_mul,hp,hp',Complex.ofReal_mul],by rw [map_mul,hq,hq']⟩

lemma Reduces.sub (h : Reduces x a) (g : Reduces y b) : Reduces (x-y) (a-b) := by
  obtain ⟨P,hp,hq⟩ := h
  obtain ⟨Q,hp',hq'⟩ := g
  exact ⟨P-Q,by rw [map_sub,hp,hp',Complex.ofReal_sub],by rw [map_sub,hq,hq']⟩

lemma Reduces.add (h : Reduces x a) (g : Reduces y b) : Reduces (x+y) (a+b) := by
  obtain ⟨P,hp,hq⟩ := h
  obtain ⟨Q,hp',hq'⟩ := g
  exact ⟨P+Q,by rw [map_add,hp,hp',Complex.ofReal_add],by rw [map_add,hq,hq']⟩

lemma Reduces.transfer (h : Reduces x a) (g : Reduces y b) (he : x = y) : a = b := by
  obtain ⟨P,hp,hq⟩ := h.sub g
  rw [he,sub_self,Complex.ofReal_zero] at hp
  exact sub_eq_zero.mp (hq.symm.trans (reduce P hp))

theorem reduction (t : Site) : Reduces (sample t) (grain t) := by
  let a := 2*t.val+59
  refine ⟨(X^1+X^119)-(X^a+X^(120-a)),?_,?_⟩
  · have h₁ := trace 1 (by decide)
    change Gon.spin 60 ^ 1 + Gon.spin 60 ^ 119 = _ at h₁
    rw [map_sub,map_add,map_add,map_pow,map_pow,map_pow,map_pow,aeval_X,h₁,trace a (by unfold a;omega),
      sample_angle]
    unfold a
    push_cast
    rfl
  have hr (k : ℕ) : (residue k : ZMod 421) = (34:ZMod 421)^k := by
    rw [residue,ZMod.natCast_mod]
    push_cast
    rfl
  rw [map_sub,map_add,map_add,map_pow,map_pow,map_pow,map_pow,aeval_X]
  unfold grain a
  rw [ZMod.natCast_mod]
  simp only [Nat.cast_add,Nat.cast_mul,hr,show ((420:ℕ):ZMod 421) = -1 by decide]
  ring

end

end RankCompetition.NR01.Odd.Thirty
