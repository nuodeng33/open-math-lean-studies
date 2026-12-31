import PolarJetLength
import Mathlib.RingTheory.Ideal.Operations

namespace PolarJet

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def clearing (S : Submodule R V) (x : V) : Ideal R where
  carrier := {r | r • x ∈ S}
  zero_mem' := by change (0 : R) • x ∈ S; rw [zero_smul]; exact S.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a+b) • x ∈ S
    rw [add_smul]
    exact S.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a*b) • x ∈ S
    rw [mul_smul]
    exact S.smul_mem a hb

theorem any_lift (S : Submodule R V) {x : V} {a b : R} {m p : ℕ}
    (h : a^m • x ∈ S) (nil : (b-a)^(p+1) • x = 0) :
    b^(m+p) • x ∈ S := by
  have h1 : a^m ∈ clearing S x := h
  have h2 : (b-a)^(p+1) ∈ clearing S x := by
    change (b-a)^(p+1) • x ∈ S
    rw [nil]
    exact S.zero_mem
  have he := (clearing S x).add_pow_mem_of_pow_mem_of_le_of_commute
    h1 h2 (show m + (p+1) ≤ m+p+1 by omega) (Commute.all _ _)
  rw [add_sub_cancel] at he
  exact he

theorem increase (S : Submodule R V) {x : V} {a : R} {m t : ℕ}
    (h : a^m • x ∈ S) (hm : m ≤ t) :
    a^t • x ∈ S :=
  (clearing S x).pow_mem_of_pow_mem h hm

end PolarJet
