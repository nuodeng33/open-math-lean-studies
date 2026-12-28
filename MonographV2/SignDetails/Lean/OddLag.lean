module
public import SignBudget.LagUniform

/-! The uniform amplifier in §10.3.2 is an odd polynomial.
The original lag program and product count are preserved. -/
@[expose] public section
open Polynomial Set
open scoped Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SignBudget.Lag.Uniform

def Symmetric (U : Poly) : Prop := ∀ x : ℝ, U.eval (-x) = U.eval x

lemma orbit_neg (r : ℕ) (x : ℝ) (i : ℕ) : orbit r (-x) i = orbit r x i := by
  induction i with
  | zero => simp only [orbit,neg_sq]
  | succ i ih => rw [orbit,orbit,ih]

lemma polyA_symmetric (r L k : ℕ) : Symmetric (polyA r L k) := by
  intro x
  simp only [eval_A,readingA,R,D,orbit_neg]

lemma denominator_symmetric (r L k : ℕ) : Symmetric (denominator r L k) := by
  intro x
  simp only [eval_denominator,readingB,D,orbit_neg]

lemma improve_symmetric {A U : Poly} (hA : Symmetric A) (hU : Symmetric U) (m : ℕ) :
    Symmetric (improve A U m) := by
  induction m with
  | zero => exact hU
  | succ m ih =>
    intro x
    simp only [improve,eval_mul,eval_sub,eval_C,hA x,ih x]

lemma normalize_symmetric {A U : Poly} (hA : Symmetric A) (hU : Symmetric U) (m : ℕ) :
    Symmetric (normalize m A U) := by
  apply improve_symmetric hA
  intro x
  rw [eval_mul,eval_mul,eval_C,eval_C,hU x]

variable {r L p m : ℕ} {S : Pool} {U : Poly}

lemma odd_downward (k : ℕ)
    (hc : weight r*(32*(L+1:ℝ)) ≤ 1) (hp : 16*(r+2)^2 ≤ 2^p)
    (hs : Built m S) (hbs : ∀ j, denominator r L j ∈ S)
    (hU : U ∈ S) (hu : All r L p k U) (hsym : Symmetric U) :
    ∃ P, Feasible (m+4*k^2+49*k+1) P ∧ Response L P ∧
      ∀ x : ℝ, P.eval (-x) = - P.eval x := by
  induction k generalizing m S U with
  | zero =>
    have hg := hs.gate hs.x_mem hU
    refine ⟨_,?_,profile_output hu hc hp,?_⟩
    · rw [show m+4*0^2+49*0+1=m+1 by omega]
      exact ⟨_,hg,scale (1/32) (made _ _ _)⟩
    intro x
    simp only [eval_mul,eval_C,eval_X,hsym x,neg_mul,mul_neg]
  | succ k ih =>
    have hg := hs.gate hU hU
    obtain ⟨T,ht,hsub,hv⟩ := normalize_built hg
      (old (hbs k) _ _) (made S U U) (budget k)
    have hbt : ∀ j, denominator r L j ∈ T := fun j => hsub (old (hbs j) _ _)
    rw [show m+4*(k+1)^2+49*(k+1)+1 =
        m+1+4*budget k+4*k^2+49*k+1 by unfold budget; ring]
    refine ih ht hbt hv (fun x t hh => hh.next (hu x t hh)) ?_
    apply normalize_symmetric (denominator_symmetric _ _ _)
    intro x
    rw [eval_mul,eval_mul,hsym x]

theorem odd_amplifier (L r p : ℕ) (hc : weight r*(32*(L+1:ℝ)) ≤ 1)
    (hp : 16*(r+2)^2 ≤ 2^p) :
    ∃ P, Feasible (L+4*p^2+57*p+54) P ∧ Response L P ∧
      ∀ x : ℝ, P.eval (-x) = - P.eval x := by
  obtain ⟨S,hs⟩ := circuit_built r L
  obtain ⟨T,ht,hsub,hu⟩ :=
    normalize_built hs.cost (mem_denominator hs p) (hs.memA p) (budget p)
  have he : All r L p p (firstInv r L p) := fun _ _ hh => hh.first
  rw [show L+4*p^2+57*p+54 = L+1+4*budget p+4*p^2+49*p+1 by
    unfold budget; ring]
  exact odd_downward p hc hp ht (fun j => hsub (mem_denominator hs j)) hu he
    (normalize_symmetric (denominator_symmetric _ _ _) (polyA_symmetric _ _ _) _)

end SignBudget.Lag.Uniform

namespace SignBudget

theorem lag_uniform_odd (L : ℕ) :
    let b := Nat.clog 2 (L+1)
    let p := Nat.clog 2 (16*(4*b+18)^2)
    ∃ P : Poly, Feasible (L+4*p^2+57*p+54) P ∧ P.comp (-X) = -P ∧
      ∀ x ∈ Icc (0:ℝ) 1, min 1 ((2:ℝ)^L*x)/1024 ≤ P.eval x ∧ P.eval x ≤ 1 := by
  let b := Nat.clog 2 (L+1)
  let p := Nat.clog 2 (16*(4*b+18)^2)
  have hb : L+1 ≤ 2^b := Nat.le_pow_clog (by decide) _
  have hp : 16*(4*b+18)^2 ≤ 2^p := Nat.le_pow_clog (by decide) _
  obtain ⟨P,hf,hg,ho⟩ := Lag.Uniform.odd_amplifier L (4*b+16) p (Lag.weight_small hb) hp
  refine ⟨P,hf,?_,fun x hx => (hg x hx.1 x ⟨le_rfl,hx.2⟩).1⟩
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_neg,eval_X,eval_neg,ho]

#print axioms lag_uniform_odd
end SignBudget
end
