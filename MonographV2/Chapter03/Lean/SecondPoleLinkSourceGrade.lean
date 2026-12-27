import SecondFiniteValuationGrade

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.StagesB TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] (S : Subring K) (t : K)

/-- Coordinates divisible by the retained scale with quotient in a
chosen coefficient subring. -/
def Marked (x : K) : Prop := x/t ∈ S

def sourceColor (j : ℕ) (z : DualNumber K) : Prop :=
  match j%4 with
  | 0 => z.snd=0 ∧ z.fst∈S
  | 1 => z.fst=0 ∧ z.snd∈S
  | 2 => z.snd=0 ∧ Marked S t z.fst
  | _ => z.fst=0 ∧ Marked S t z.snd

private theorem source_split (j : ℕ) : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega

theorem mark_zero : Marked S t 0 := by rw [Marked,zero_div];exact S.zero_mem

variable {S t}

theorem Marked.add {x y : K} (hx : Marked S t x) (hy : Marked S t y) : Marked S t (x+y) := by
  rw [Marked,add_div]
  exact S.add_mem hx hy

theorem Marked.neg {x : K} (hx : Marked S t x) : Marked S t (-x) := by
  rw [Marked,neg_div]
  exact S.neg_mem hx

theorem Marked.mul_left {x y : K} (hx : x∈S) (hy : Marked S t y) : Marked S t (x*y) := by
  rw [Marked,mul_div_assoc]
  exact S.mul_mem hx hy

theorem Marked.mul_right {x y : K} (hx : Marked S t x) (hy : y∈S) : Marked S t (x*y) := by
  rw [mul_comm]
  exact Marked.mul_left hy hx

theorem Marked.down {x : K} (ht : t≠0) (hm : t∈S) (hx : Marked S t x) : x∈S := by
  have h := S.mul_mem (show x/t∈S from hx) hm
  rwa [div_mul_cancel₀ _ ht] at h

variable (S t)
private theorem source_snd (x y : DualNumber K) : (x*y).snd=x.fst*y.snd+x.snd*y.fst := rfl

/-- A grade for generation in an actual coefficient subring. -/
def sourceGrade (ht : t≠0) (hm : t∈S) : Grade (DualNumber K) where
  pure := sourceColor S t
  zero j := by
    rcases source_split j with h|h|h|h <;> simp [sourceColor,h,mark_zero]
  one := by simp [sourceColor]
  add {j x y} hx hy := by
    rcases source_split j with h|h|h|h <;>
      simp only [sourceColor,h] at hx hy ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩ <;> rcases hy with ⟨hy0,hyv⟩ <;>
      refine ⟨by simp [hx0,hy0],?_⟩ <;>
      first | exact S.add_mem hxv hyv | exact Marked.add hxv hyv
  neg {j x} hx := by
    rcases source_split j with h|h|h|h <;>
      simp only [sourceColor,h] at hx ⊢ <;>
      rcases hx with ⟨hx0,hxv⟩ <;>
      refine ⟨by simp [hx0],?_⟩ <;>
      first | exact S.neg_mem hxv | exact Marked.neg hxv
  mul {i j x y} hx hy := by
    rcases source_split i with hi|hi|hi|hi <;> rcases source_split j with hj|hj|hj|hj
    all_goals
      simp only [sourceColor,hi,hj] at hx hy
      rw [sourceColor,Nat.add_mod i j 4,hi,hj]
      rcases hx with ⟨hx0,hxv⟩
      rcases hy with ⟨hy0,hyv⟩
      constructor
      · simp [hx0,hy0]
      · simp (config := {failIfUnchanged := false}) only [fst_mul,source_snd,hx0,hy0,mul_zero,zero_add,add_zero]
        first
        | exact S.zero_mem
        | exact mark_zero _ _
        | exact S.mul_mem hxv hyv
        | exact Marked.mul_left hxv hyv
        | exact Marked.mul_right hxv hyv
        | exact S.mul_mem (Marked.down ht hm hxv) (Marked.down ht hm hyv)
  period {i j x} h hx := by simpa only [sourceColor,←h] using hx

#print axioms Marked
#print axioms sourceColor
#print axioms sourceGrade
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
