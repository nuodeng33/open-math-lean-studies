module

public import LogRank.ArcGateMarks

/-! A change outside the allowed word lengths cannot affect the assembled polynomial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

variable {k h : ℕ}

omit [Fintype Z] in
theorem stack_at {M N : Bi Z d}
    (hm : ∀ i (a b : Key Z d), a.val.length ≤ k → b.val.length ≤ k → M i (a,b) = N i (a,b))
    (z x y : Tape (Key Z d) h)
    (hx : ∀ i, (x i).val.length ≤ k) (hy : ∀ i, (y i).val.length ≤ k) :
    stack M h z (x,y) = stack N h z (x,y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := (prependSlot _ _).surjective y
    obtain ⟨⟨i,z⟩,rfl⟩ := (prependSlot _ _).surjective z
    change stack M _ (Match.cons i z) (Match.cons a x,Match.cons b y) =
      stack N _ (Match.cons i z) (Match.cons a x,Match.cons b y)
    rw [stack_cons,stack_cons,hm i a b (hx 0) (hy 0),ih z x y
      (fun u => hx u.succ) (fun u => hy u.succ)]

theorem null_cuts (x : Tape (Key Z d) h) : cuts (1 : Op Z d) 0 h x = 0 := by
  funext j
  simpa [dotProduct,mul_ite] using cuts_dot (1 : Op Z d) 0 x
    (fun a => if a = j then 1 else 0)

theorem cuts_short (hf : DegreeLE f k) (x : Tape (Key Z d) h) (i : Fin h)
    (hi : k < (x i).val.length) : cuts 1 f h x = 0 := by
  induction h generalizing f with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change cuts 1 f _ (Match.cons a x) = 0
    rw [cuts_cons,take_one]
    cases i using Fin.cases with
    | zero =>
      change k < a.val.length at hi
      have hz : slice f a = 0 := funext fun b => slice_shrink hf a b (by omega)
      rw [hz,null_cuts]
    | succ i => exact ih (slice_degree hf a) x i hi

theorem jets_short (hf : DegreeLE f k) (x : Tape (Key Z d) h)
    (hx : ¬∀ i, (x i).val.length ≤ k)
    (r : ℝ) (H : Op Z d) (s : ℕ) (g : Option (Key Z d) → ℂ) :
    jets r 1 H f s h x g = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  simp [jets,cuts_short hf x i (lt_of_not_ge hi),liftT,read,poly]

theorem joined_agree {M N : Bi Z d}
    (hm : ∀ i (a b : Key Z d), a.val.length ≤ k → b.val.length ≤ k → M i (a,b) = N i (a,b))
    (hf : DegreeLE f k) (r : ℝ) (H : Op Z d) (s h : ℕ) :
    joined r 1 H M f s h = joined r 1 H N f s h := by
  funext z g
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  by_cases hx : ∀ i, (x i).val.length ≤ k
  · by_cases hy : ∀ i, (y i).val.length ≤ k
    · rw [stack_at hm z x y hx hy]
    simp [doubled,ct,jets_short hf y hy]
  simp [doubled,ct,jets_short hf x hx]

end GateProof

end LogRank.Square.Fast.Arc
