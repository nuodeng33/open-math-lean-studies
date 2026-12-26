import BRawBasis

/-! After a horizontal translation subtract the new constant from every operand. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]
  {D E : Type} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
  {A A' : D →ₗ[K] K[X]} {B B' : E →ₗ[K] K[X]} {p q : K[X]} {n d : ℕ}

def shift (h : K) (p : K[X]) := taylor h p - C (eval h p)

omit [Nontrivial K] in
lemma shift_zero (h : K) (p : K[X]) : eval 0 (shift h p) = 0 := by
  simp [shift,taylor_eval]

omit [Nontrivial K] in
lemma shift_back (h : K) (hz : eval 0 p = 0) : shift (-h) (shift h p) = p := by
  simp only [shift,map_sub,taylor_taylor,taylor_C,eval_sub,taylor_eval,eval_C,neg_add_cancel,
    taylor_zero,hz,map_zero]
  ring

omit [Nontrivial K] in
lemma shift_add (h : K) (p q : K[X]) : shift h (p+q) = shift h p + shift h q := by
  simp only [shift,map_add,eval_add];ring

omit [Nontrivial K] in
lemma shift_scale (h c : K) (p : K[X]) : shift h (c • p) = c • shift h p := by
  simp only [shift,smul_eq_C_mul,taylor_mul,taylor_C,eval_mul,eval_C,map_mul];ring

omit [Nontrivial K] in
lemma shift_product (h : K) (p q : K[X]) :
    shift h (p*q) = shift h p * shift h q + eval h q • shift h p + eval h p • shift h q := by
  simp only [shift,smul_eq_C_mul,taylor_mul,eval_mul,map_mul];ring

def Carries (h : K) (A : D →ₗ[K] K[X]) (B : E →ₗ[K] K[X]) :=
  ∀ x, shift h (A x) ∈ LinearMap.range B

def Step (h : K) (B : E →ₗ[K] K[X]) (p q : K[X]) :=
  shift h p - q ∈ LinearMap.range B

variable {h : K}

omit [Nontrivial K] in
lemma Carries.next (hc : Carries h A B) (hs : Step h B p q) :
    Carries h (join A p) (join B q) := by
  intro x
  rw [join_apply,shift_add,shift_scale]
  apply (LinearMap.range _).add_mem (join_range (hc x.1))
  apply (LinearMap.range _).smul_mem
  have hm : shift h p - q ∈ LinearMap.range (join B q) := join_range hs
  simpa using (LinearMap.range _).add_mem hm (join_self B q)

omit [Nontrivial K] in
lemma Carries.operand (hc : Carries h A B) (hs : Step h B p q) (x : D) :
    ∃ y, shift h (p+A x) = q+B y := by
  have hm : shift h (p+A x)-q ∈ LinearMap.range B := by
    rw [shift_add,add_comm (shift h p),add_sub_assoc]
    exact (LinearMap.range B).add_mem (hc x) hs
  obtain ⟨y,hy⟩ := hm
  exact ⟨y,by rw [hy];ring⟩

omit [Nontrivial K] in
lemma pivot_step {p' q' : K[X]} (hp : shift h p = p') (hq : shift h q = q')
    (hm : p' ∈ LinearMap.range B) (hn : q' ∈ LinearMap.range B) :
    Step h B (p*q) (p'*q') := by
  unfold Step
  rw [shift_product,hp,hq,add_assoc,add_sub_cancel_left]
  exact (LinearMap.range B).add_mem ((LinearMap.range B).smul_mem _ hm)
    ((LinearMap.range B).smul_mem _ hn)

end
end MultiplicationBudget.BRawRing
