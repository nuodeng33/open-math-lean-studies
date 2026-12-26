import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
set_option linter.style.haveILetI false
variable {S E I:Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field E]

/-- The true least common valuation of a nonzero positive-order tuple.
The lemma also works for non-finite I because natural orders are well ordered. -/
theorem leading_tuple (q:S→+*E) (π:S) (hp:Irreducible π) (_hπ:q π=0)
    (b:I→S) (hb:b≠0) (hz:∀ j,q (b j)=0) :
    ∃ d:ℕ, 1≤d ∧ ∃ u:I→S, (∀ j,b j=π^d*u j) ∧ q∘u≠0 := by
  classical
  have hnon : ∃ j,b j≠0 := by
    by_contra H
    push Not at H
    exact hb (funext H)
  have he : ∃ d:ℕ, ∃ j,∃ w:Sˣ, b j=(w:S)*π^d := by
    obtain ⟨j,hj⟩:=hnon
    obtain ⟨n,w,hw⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hj hp
    exact ⟨n,j,w,hw⟩
  let d:=Nat.find he
  obtain ⟨j,w,hw⟩:=Nat.find_spec he
  change b j=(w:S)*π^d at hw
  have hd : 1≤d := by
    by_contra h
    have : d=0:=by omega
    have H := congrArg q hw
    rw [hz, this,pow_zero,mul_one] at H
    exact (Units.map q.toMonoidHom w).ne_zero H.symm
  have hdiv : ∀ j, ∃ u:S,b j=π^d*u := by
    intro j
    by_cases hj : b j=0
    · exact ⟨0,by rw [hj,mul_zero]⟩
    obtain ⟨n,w',hn⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hj hp
    have hdn:d≤n:=Nat.find_min' he ⟨j,w',hn⟩
    refine ⟨(w':S)*π^(n-d),?_⟩
    calc
      b j = (w':S)*π^n := hn
      _ = (w':S)*(π^d*π^(n-d)) := by rw [← pow_add,Nat.add_sub_of_le hdn]
      _ = _ := by ring
  choose u hu using hdiv
  refine ⟨d,hd,u,hu,?_⟩
  intro H
  have Hu : q (u j)=0:=congrFun H j
  have H' : u j=(w:S) := by
    apply mul_left_cancel₀ (pow_ne_zero d hp.ne_zero)
    rw [←hu,hw,mul_comm]
  rw [H'] at Hu
  exact (Units.map q.toMonoidHom w).ne_zero Hu

#print axioms leading_tuple
end
end MultiplicationBudget.BReflection.Semilinear
