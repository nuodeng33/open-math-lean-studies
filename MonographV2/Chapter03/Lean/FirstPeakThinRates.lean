import SixthBranchForce
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-! Choose two physical scales by consecutive maxima. Either endpoint can be attained with equality by several coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open MF25.ReflectionSixthPacket.Lift
def grade : Fin 8 → ℕ := ![1,1,1,3,3,2,2,2]
def phase (i : Fin 8) : ℕ := if i.val<6 then 1 else 0

variable {K A F Γ : Type} [Field K] [CommRing A] [Field F] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ} {ι : A →+* K} {ψ : A →+* F}

structure Scales (ν : Valuation K Γ) (ι : A →+* K) (ψ : A →+* F)
    (x : Fin 8 → K) (u v : K) (inner : Bool) (y : Fin 8 → A) : Prop where
  un : u≠0
  vn : v≠0
  up : ν u<1
  vp : if inner then v=1 else ν v<1
  repr : ∀ i, x i=u^grade i*v^phase i*ι (y i)
  highest : ∃ i : Fin 8, i.val<6 ∧ ψ (y i)≠0
  large : inner=false → ψ (y 6)≠0 ∨ ψ (y 7)≠0

theorem first [IsAlgClosed K] (red : Reduction ν ι ψ) (x : Fin 8 → K)
    (s : ∀ i, ν (x i)<1) (r : x 5≠0) :
    ∃ (u : K) (y : Fin 8 → A), u≠0 ∧ ν u<1 ∧
      Reduction.Represents ι grade x u y ∧ ∃ i, ψ (y i)≠0 := by
  classical
  have p (i : Fin 8) : 0<grade i := by fin_cases i <;> decide
  choose root power using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (p i)
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun m => ν (root m))
    Finset.univ_nonempty
  have bound (i : Fin 8) : ν (x i)≤ν (root j)^grade i := by
    rw [←power i,map_pow]
    exact pow_le_pow_left₀ zero_le (maximal _ (Finset.mem_univ i)) _
  have pos : 0<ν (root j) := by
    have e : 0<ν (root j)^grade 5 := (ν.pos_iff.mpr r).trans_le (bound 5)
    exact pos_of_ne_zero (fun h => (by rw [h,zero_pow (p 5).ne'] at e;exact lt_irrefl _ e))
  have nz := ν.pos_iff.mp pos
  have small : ν (root j)<1 := by
    by_contra! h
    have a := one_le_pow₀ (n:=grade j) h
    rw [←map_pow,power] at a
    exact (s j).not_ge a
  obtain ⟨y,e⟩ := red.divide_out grade x (root j) nz bound
  refine ⟨root j,y,nz,small,e,j,?_⟩
  intro h
  have t := mul_lt_mul_of_pos_left ((red.kernel _).mpr h) (pow_pos pos (grade j))
  rw [mul_one,←map_pow,←map_mul,←e j,power] at t
  exact lt_irrefl _ t

theorem select [IsAlgClosed K] (red : Reduction ν ι ψ) (x : Fin 8 → K)
    (s : ∀ i, ν (x i)<1) (r : x 5≠0) :
    ∃ u v m y, Scales ν ι ψ x u v m y := by
  classical
  obtain ⟨u,y,un,up,eq,j,nj⟩ := first red x s r
  by_cases high : ∃ i : Fin 8, i.val<6 ∧ ψ (y i)≠0
  · refine ⟨u,1,true,y,un,one_ne_zero,up,by simp,?_,high,fun h => False.elim (by cases h)⟩
    intro i
    rw [one_pow,mul_one];exact eq i
  push Not at high
  let l (i : Fin 8) := if i.val<6 then ι (y i) else 0
  obtain ⟨a,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun i => ν (l i))
    Finset.univ_nonempty
  have pos : 0<ν (l a) := by
    have n : ι (y 5)≠0 := fun e => r ((eq 5).trans (by rw [e,mul_zero]))
    exact (ν.pos_iff.mpr n).trans_le (maximal 5 (Finset.mem_univ _))
  have a6 : a.val<6 := by
    by_contra h
    simp only [l,ite_eq_right h,map_zero] at pos
    exact lt_irrefl _ pos
  have vp : ν (l a)<1 := by
    simp only [l,ite_eq_left a6]
    exact (red.kernel _).mpr (high a a6)
  have limit (i : Fin 8) : ν (ι (y i))≤ν (l a)^phase i := by
    unfold phase
    split
    · rename_i h
      rw [pow_one]
      have t := maximal i (Finset.mem_univ _)
      change ν (l i)≤ν (l a) at t
      rwa [show l i=ι (y i) by simp only [l,ite_eq_left h]] at t
    rw [pow_zero];exact red.integral _
  have n := ν.pos_iff.mp pos
  obtain ⟨w,d⟩ := red.divide_out phase (ι ∘ y) (l a) n limit
  refine ⟨u,l a,false,w,un,n,up,vp,?_,⟨a,a6,?_⟩,?_⟩
  · intro i
    have f : ι (y i)=l a^phase i*ι (w i) := d i
    rw [eq i,f,mul_assoc]
  · intro h
    have t := d a
    have h' : l a=l a*ι (w a) := by
      simpa only [phase,ite_eq_left a6,pow_one,Function.comp_apply,l] using t
    have b := mul_lt_mul_of_pos_left ((red.kernel _).mpr h) pos
    rw [mul_one,←map_mul,←h'] at b
    exact lt_irrefl _ b
  intro _
  have j6 : ¬ j.val<6 := fun h => nj (high j h)
  have t : ι (y j)=l a^phase j*ι (w j) := d j
  rw [phase,ite_eq_right j6,pow_zero,one_mul] at t
  have wj : ψ (w j)≠0 := by rwa [←red.injective t]
  rcases (show j=6 ∨ j=7 by omega) with rfl|rfl
  · exact Or.inl wj
  exact Or.inr wj

#print axioms first
#print axioms select
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
