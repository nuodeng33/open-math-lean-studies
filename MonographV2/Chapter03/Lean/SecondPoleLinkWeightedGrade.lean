import SecondPoleLinkSourceGrade
import SecondPoleLinkBackwardSolve

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.StagesB TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]

def oddDivide (b : K) : DualNumber K →+* DualNumber K where
  toFun x := ⟨x.fst,x.snd/b⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · rfl
    change (0:K)/b=0
    exact zero_div _
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    change (0:K)/b=0
    exact zero_div _
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change (x.snd+y.snd)/b=x.snd/b+y.snd/b
    exact add_div _ _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change (x.fst*y.snd+x.snd*y.fst)/b=x.fst*(y.snd/b)+x.snd/b*y.fst
    ring

def weightedGrade (S : Subring K) (A B : K) (ht : A≠0) (hm : A∈S) : Grade (DualNumber K) where
  pure i x := (sourceGrade S A ht hm).pure i (oddDivide B x)
  zero i := by rw [map_zero];exact (sourceGrade S A ht hm).zero i
  one := by rw [map_one];exact (sourceGrade S A ht hm).one
  add {j x y} hx hy := by rw [map_add];exact (sourceGrade S A ht hm).add hx hy
  neg {j x} hx := by rw [map_neg];exact (sourceGrade S A ht hm).neg hx
  mul {i j x y} hx hy := by rw [map_mul];exact (sourceGrade S A ht hm).mul hx hy
  period {i j x} h hx := (sourceGrade S A ht hm).period h hx

theorem cancel_even (S : Subring K) (A B : K) (ht : A≠0) (hm : A∈S)
    (z : DualNumber K) (hx : z.fst/A≠0) (hu : (z.fst/A)⁻¹∈S) :
    let g := weightedGrade S A B ht hm
    (∀ x : DualNumber K, x.fst=0 → g.pure 3 (x*z) → g.pure 1 x) ∧
    (∀ x : DualNumber K, x.snd=0 → g.pure 2 (z*x) → g.pure 0 x) := by
  constructor
  · intro x h he
    have hh : ((x.fst*z.snd+x.snd*z.fst)/B)/A∈S := he.2
    rw [h,zero_mul,zero_add,show x.snd*z.fst/B/A=x.snd/B*(z.fst/A) by ring] at hh
    have hp := S.mul_mem hh hu
    rw [mul_assoc,mul_inv_cancel₀ hx,mul_one] at hp
    exact ⟨h,hp⟩
  intro x h he
  have hh : z.fst*x.fst/A∈S := he.2
  rw [show z.fst*x.fst/A=x.fst*(z.fst/A) by ring] at hh
  have hp := S.mul_mem hh hu
  rw [mul_assoc,mul_inv_cancel₀ hx,mul_one] at hp
  exact ⟨by change x.snd/B=0;rw [h,zero_div],hp⟩

theorem cancel_odd (S : Subring K) (A B : K) (ht : A≠0) (hm : A∈S)
    (z : DualNumber K) (hx : z.snd/B≠0) (hu : (z.snd/B)⁻¹∈S) :
    let g := weightedGrade S A B ht hm
    (∀ x : DualNumber K, x.snd=0 → g.pure 3 (x*z) → g.pure 2 x) ∧
    (∀ x : DualNumber K, x.snd=0 → g.pure 1 (z*x) → g.pure 0 x) := by
  constructor
  · intro x h he
    have hh : ((x.fst*z.snd+x.snd*z.fst)/B)/A∈S := he.2
    rw [h,zero_mul,add_zero,show x.fst*z.snd/B/A=x.fst/A*(z.snd/B) by ring] at hh
    have hp := S.mul_mem hh hu
    rw [mul_assoc,mul_inv_cancel₀ hx,mul_one] at hp
    exact ⟨by change x.snd/B=0;rw [h,zero_div],hp⟩
  intro x h he
  have hh : (z.fst*x.snd+z.snd*x.fst)/B∈S := he.2
  rw [h,mul_zero,zero_add,show z.snd*x.fst/B=x.fst*(z.snd/B) by ring] at hh
  have hp := S.mul_mem hh hu
  rw [mul_assoc,mul_inv_cancel₀ hx,mul_one] at hp
  exact ⟨by change x.snd/B=0;rw [h,zero_div],hp⟩

#print axioms oddDivide
#print axioms weightedGrade
#print axioms cancel_even
#print axioms cancel_odd
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
