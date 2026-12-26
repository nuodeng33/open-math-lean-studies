import BRingCentered
import OrderedB.Top
import Mathlib.Algebra.Polynomial.Taylor

/-! Triangular coordinates for the original ordered program with the constant slot removed. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]
  {D E : Type} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
  {A A' : D →ₗ[K] K[X]} {B B' : E →ₗ[K] K[X]} {p q : K[X]} {n d : ℕ}

structure Basis (A : D →ₗ[K] K[X]) (d : ℕ) : Prop where
  injective : Function.Injective A
  bound : ∀ x, (A x).natDegree ≤ d
  origin : ∀ x, eval 0 (A x) = 0

structure Pivot (p : K[X]) (n : ℕ) : Prop where
  monic : p.Monic
  height : p.natDegree = n
  origin : eval 0 p = 0

omit [Nontrivial K] in
theorem Pivot.mul (hp : Pivot p n) (hq : Pivot q d) : Pivot (p*q) (n+d) :=
  ⟨hp.monic.mul hq.monic,by rw [hp.monic.natDegree_mul hq.monic,hp.height,hq.height],
    by rw [eval_mul,hp.origin,zero_mul]⟩

omit [Nontrivial K] in
lemma Pivot.adjust (hp : Pivot p n) (h : Basis A d) (lt : d < n) (x : D) :
    Pivot (p+A x) n := by
  have he : (A x).natDegree < p.natDegree := by rw [hp.height];exact (h.bound _).trans_lt lt
  exact ⟨hp.monic.add_of_left (degree_lt_degree he),
    (natDegree_add_eq_left_of_natDegree_lt he).trans hp.height,
    by rw [eval_add,h.origin,hp.origin,add_zero]⟩

def join (A : D →ₗ[K] K[X]) (p : K[X]) : (D × K) →ₗ[K] K[X] where
  toFun x := A x.1 + x.2 • p
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul];abel
  map_smul' a x := by simp [smul_add,smul_smul]

omit [Nontrivial K] in
lemma join_apply (x : D × K) : join A p x = A x.1 + x.2 • p := rfl

omit [Nontrivial K] in
lemma join_range (hq : q ∈ LinearMap.range A) : q ∈ LinearMap.range (join A p) := by
  obtain ⟨x,rfl⟩ := hq
  exact ⟨(x,0),by simp [join_apply]⟩

omit [Nontrivial K] in
lemma join_self (A : D →ₗ[K] K[X]) (p : K[X]) : p ∈ LinearMap.range (join A p) :=
  ⟨(0,1),by simp [join_apply]⟩

omit [Nontrivial K] in
theorem Basis.next (h : Basis A d) (hp : Pivot p n) (lt : d < n) : Basis (join A p) n := by
  refine ⟨?_,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,c⟩ e
    change A x + c • p = 0 at e
    have hn := congrArg (fun q : K[X] => q.coeff n) e
    have hi : p.coeff n = 1 := hp.height ▸ hp.monic.coeff_natDegree
    have hc : c = 0 := by
      simpa [coeff_eq_zero_of_natDegree_lt ((h.bound x).trans_lt lt),hi,smul_eq_C_mul] using hn
    subst c
    have he : A x = A 0 := by simpa using e
    exact Prod.ext (h.injective he) rfl
  · intro x
    exact (natDegree_add_le ..).trans (max_le ((h.bound x.1).trans lt.le)
      ((natDegree_smul_le ..).trans hp.height.le))
  intro x
  rw [join_apply,eval_add,h.origin,smul_eq_C_mul,eval_mul,hp.origin,mul_zero,add_zero]

end
end MultiplicationBudget.BRawRing
