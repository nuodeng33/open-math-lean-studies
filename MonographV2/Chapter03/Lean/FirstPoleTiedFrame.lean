import FirstPoleTiedRoot
import FirstPoleTiedOffset

/-! Rescale only the three odd entries. The square of the scaling factor
becomes an integral coordinate and is allowed to reduce to zero. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
open IsLocalRing
set_option maxRecDepth 56000
set_option maxHeartbeats 6200000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K}

structure Frame (V : Valuation K Γ) (R S : K) (z : Fin 11 → K) : Prop where
  r : V R≤1
  t : V S≤1
  b : z 1=1
  bound : Bounded V z
  eq : ∀ j,liftRow R S z j=0

theorem Chart.frame {h s : Bool} (p : Chart V h s R S z) (b : z 1=1) :
    Frame V R S z := ⟨p.r.le,p.t.le,b,p.bound,p.eq⟩

theorem Chart.frame_at_unit (p : Chart V false false R S z) (e : V (z 1)=1) :
    Frame V (z 1^2) 1 (divide (z 1) 1 z) := by
  have hr : R=1 := p.r
  have hs : S=1 := p.t
  subst R S
  have b := p.b
  have half (i : Fin 11) (u : i≠7) (c : i≠8) : V (z i/z 1)≤1 := by
    rw [V.map_div,e,div_one]
    exact p.bound i u c
  have mid (i : Fin 11) (u : i≠7) (c : i≠8) : V (z i/(1:K))≤1 := by
    rw [div_one]
    exact p.bound i u c
  refine ⟨by rw [map_pow,e,one_pow],by rw [map_one],div_self b,?_,?_⟩
  · intro i u c
    fin_cases i
    · exact mid 0 (by decide) (by decide)
    · exact half 1 (by decide) (by decide)
    · exact p.bound 2 (by decide) (by decide)
    · exact mid 3 (by decide) (by decide)
    · exact half 4 (by decide) (by decide)
    · exact p.bound 5 (by decide) (by decide)
    · exact p.bound 6 (by decide) (by decide)
    · exact (u rfl).elim
    · exact (c rfl).elim
    · exact mid 9 (by decide) (by decide)
    · exact half 10 (by decide) (by decide)
  apply lift_zero _ b one_ne_zero (mul_one _).symm (one_pow _)
  rw [divide_eq b one_ne_zero]
  intro j
  have h : liftTerm 1 1 z=termEval z := by funext t; simp [liftTerm]
  simpa only [liftRow,h,evalTerms] using p.eq j

theorem Frame.integral (p : Frame V R S z) (hu : V (z 7)≤1) (hc : 1<V (z 8)) :
    ∀ i,V (affinePoint z i)≤1 := by
  have n : z 8≠0 := (map_ne_zero V).mp (zero_lt_one.trans hc).ne'
  intro i
  by_cases a : i=7
  · subst i;change V (1*z 7)≤1;rw [one_mul];exact hu
  by_cases b : i=8
  · subst i;rw [c_unit n,map_one]
  have eq : affinePoint z i=z i := by
    fin_cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim
  rw [eq]
  exact p.bound i a b

theorem Frame.affine (p : Frame V R S z) (hc : 1<V (z 8)) (j : Fin 11) :
    fragment R S (affinePoint z) 0 j+z 8*fragment R S (affinePoint z) 1 j=0 := by
  rw [←separate,restore ((map_ne_zero V).mp (zero_lt_one.trans hc).ne'),p.eq]

theorem Frame.reduce (p : Frame V R S z) :
    ∀ j,clearedRow (ground V R) (ground V S) (bit (hasPole V (z 7)))
      (bit (hasPole V (z 8))) (picture V z) j=0 := by
  have b := p.bound
  have hR := p.r
  have hS := p.t
  have eq := p.eq
  let U := poleDiv V (z 7)
  let C := poleDiv V (z 8)
  obtain ⟨hu,uu,ur⟩ := pole_bounds V (z 7)
  obtain ⟨hc,cc,cr⟩ := pole_bounds V (z 8)
  have full (i : Fin 11) : V (clearVec U C z i)≤1 := by
    fin_cases i
    · exact b 0 (by decide) (by decide)
    · exact b 1 (by decide) (by decide)
    · exact b 2 (by decide) (by decide)
    · exact b 3 (by decide) (by decide)
    · exact b 4 (by decide) (by decide)
    · exact b 5 (by decide) (by decide)
    · exact b 6 (by decide) (by decide)
    · exact uu
    · exact cc
    · exact b 9 (by decide) (by decide)
    · exact b 10 (by decide) (by decide)
  intro j
  have x := reduce_zero V R S U C _ hR hS hu hc full j
    (by rw [clear_eq,eq j,mul_zero])
  unfold U C at x
  rw [ur,cr] at x
  exact x

#print axioms Chart.frame
#print axioms Chart.frame_at_unit
#print axioms Frame.integral
#print axioms Frame.affine
#print axioms Frame.reduce
end
end MultiplicationBudget.BReflection.Balanced
