import ParityValVec
import ParityValPlace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-! Spectral data in an algebraic closure of the residue field. The
quadratic formula is used only to get a pair of roots, not to assert that
they are distinct. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra F K]
  {z t G E α β d : K} {n : ℕ}


structure Spec (F : Type) [Field F] [Algebra F K] (z t G α β : K) : Prop where
  sum : z = α+β-1
  prod : t*G = (α-1)*(1-β)
  tr : Transcendental F β
  tn : Transcendental F t
  gn : G≠0
  alg : IsAlgebraic F G

theorem spectral [IsAlgClosed K] (h2 : (2:K)≠0) (ht : Transcendental F t)
    (hg : IsAlgebraic F G) (hG : G≠0) (z : K) : ∃ α β, Spec F z t G α β := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((z-1)^2 + 4*(t*G)) (show 0<(2:ℕ) by decide)
  let a := (z+1+u)/2
  let b := (z+1-u)/2
  have hs : z = a+b-1 := by unfold a b;field_simp;ring
  have hp : t*G = (a-1)*(1-b) := by
    unfold a b
    field_simp
    linear_combination -hu
  by_cases hb : Transcendental F b
  · exact ⟨a,b,hs,hp,hb,ht,hG,hg⟩
  · have hbt := (not_not.mp hb : IsAlgebraic F b)
    have ha : Transcendental F a := by
      intro ha
      apply ht
      have he : t = (a-1)*(1-b)/G := (eq_div_iff hG).mpr hp
      let C := algebraicClosure F K
      rw [he,←mem_algebraicClosure_iff]
      exact C.div_mem (C.mul_mem (C.sub_mem (mem_algebraicClosure_iff.mpr ha) C.one_mem)
        (C.sub_mem C.one_mem (mem_algebraicClosure_iff.mpr hbt))) (mem_algebraicClosure_iff.mpr hg)
    refine ⟨b,a,hs.trans (by ring),hp.trans (by ring),ha,ht,hG,hg⟩

namespace Spec
variable (h : Spec F z t G α β)
include h

theorem t_ne : t≠0 := by rintro rfl;exact h.tn (isAlgebraic_zero ..)
theorem beta_ne : β≠0 := by rintro rfl;exact h.tr (isAlgebraic_zero ..)
theorem alpha_ne_one : α≠1 := by
  rintro rfl
  exact mul_ne_zero h.t_ne h.gn (h.prod.trans (by ring))
theorem beta_ne_one : β≠1 := by rintro rfl;exact h.tr (isAlgebraic_one ..)
theorem beta_pow (hn : 0<n) : β^n≠1 := by
  intro he
  apply h.tr.pow hn
  rw [he]
  exact isAlgebraic_one ..
theorem beta_root : (β-1)*z+t*G=β*(β-1) := by rw [h.sum,h.prod];ring
theorem alpha_root : (α-1)*z+t*G=α*(α-1) := by rw [h.sum,h.prod];ring

end Spec

def rot (z t G : K) (x : Vec K) : Vec K :=
  (z*x.1+t*x.2.1,x.2.1+G*x.1,x.2.2)
def turns (z t G : K) (x : Vec K) : ℕ → Vec K
  | 0 => x
  | j+1 => rot z t G (turns z t G x j)

def cov (β t : K) (x : Vec K) := (β-1)*x.1+t*x.2.1

theorem cov_rot (h : (β-1)*z+t*G=β*(β-1)) (x : Vec K) :
    cov β t (rot z t G x)=β*cov β t x := by
  dsimp [rot,cov]
  linear_combination x.1*h

theorem cov_turns (h : (β-1)*z+t*G=β*(β-1)) (x : Vec K) (n : ℕ) :
    cov β t (turns z t G x n)=β^n*cov β t x := by
  induction n with
  | zero => simp [turns]
  | succ n ih => rw [turns,cov_rot h,ih,pow_succ];ring

theorem turns_third (z t G : K) (x : Vec K) (n : ℕ) :
    (turns z t G x n).2.2=x.2.2 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

#print axioms spectral
#print axioms cov_turns

end MAIS.CoinLine.Parity.Val
