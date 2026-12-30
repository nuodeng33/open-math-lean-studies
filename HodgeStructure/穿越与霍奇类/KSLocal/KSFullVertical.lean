import KSFullNerve

namespace KSKoszul

namespace Atlas
variable {A : Atlas} {p : ℕ}

def rowPart (n : ℕ) (x : A.Row p) : A.Row p := fun i => part n (x i)
def single (n : ℕ) (x : A.Row p) := ∀ i, Pure n (x i)

def sign (x : A.Row p) : A.Row p := fun i j k =>
  if (wt j + wt k) % 2 = 0 then x i j k else -x i j k

theorem signAdd (x y : A.Row p) : sign (x+y) = sign x + sign y := by
  funext i j k
  simp only [sign,Pi.add_apply]
  split <;> simp [add_comm]

theorem twice (x : A.Row p) : sign (sign x) = x := by
  funext i j k
  simp only [sign]
  split <;> simp

theorem signPure {x : A.Row p} {n : ℕ} (h : single n x) :
    sign x = if n%2=0 then x else -x := by
  funext i j k
  by_cases q : wt j + wt k=n
  · simp only [sign,q]; split <;> rfl
  simp only [sign]
  split_ifs <;> simp [(h i).vanish q]

theorem parts (x : A.Row p) :
    x = rowPart 0 x + rowPart 1 x + rowPart 2 x + rowPart 3 x + rowPart 4 x := by
  funext i j k
  fin_cases j <;> fin_cases k <;> simp [rowPart,part,wt]

theorem verticalAdd (x y : A.Row p) :
    A.vertical p (x+y) = A.vertical p x + A.vertical p y :=
  funext (fun _ => productAdd _ _ _ _)

theorem verticalNeg (x : A.Row p) :
    A.vertical p (-x) = -A.vertical p x := by
  have h := verticalAdd x (-x)
  rw [add_neg_cancel,A.initialVertical] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem verticalSign (x : A.Row p) :
    A.vertical p (sign x) = -sign (A.vertical p x) := by
  funext i j k
  fin_cases j <;> fin_cases k <;> simp [sign,vertical,row₀,row₁,row₂,row₃,D,wt] <;> abel

theorem singleUp {x : A.Row p} {n : ℕ} (h : single n x) : single (n+1) (A.vertical p x) := by
  intro i
  exact ((upOne _ _ _ n).symm.trans (congrArg (product _ _) (h i)))

theorem asSingle (x : A.Row p) (n : ℕ) : single n (rowPart n x) := fun _ => ofPart _ _

end Atlas

namespace Nerve
open Atlas
variable {A : Atlas} (N : Nerve A)

theorem withSign (p i : ℕ) (hi : i ≤ p+1) (x : A.Row p) :
    N.r p i (sign x) = sign (N.r p i x) := by
  have h (n : ℕ) : N.r p i (sign (rowPart n x)) = sign (N.r p i (rowPart n x)) := by
    rw [signPure (asSingle x n),signPure (N.preserve p i hi _ _ (asSingle x n))]
    split <;> simp
  rw [parts x]
  simp only [signAdd,map_add,h]

theorem signedFace (p i : ℕ) (hi : i ≤ p+1) (x : A.Row p) :
    N.alt p i (sign x) = sign (N.alt p i x) ∧
    A.vertical (p+1) (N.alt p i x) = N.alt p i (A.vertical p x) := by
  unfold alt
  split
  · exact ⟨N.withSign p i hi x,N.chain p i hi x⟩
  refine ⟨?_,by rw [AddMonoidHom.neg_apply,verticalNeg,N.chain p i hi,AddMonoidHom.neg_apply]⟩
  rw [AddMonoidHom.neg_apply,N.withSign p i hi,AddMonoidHom.neg_apply]
  funext a j k
  simp only [sign,Pi.neg_apply]
  split <;> simp

theorem sliceChain (p n : ℕ) (hn : n ≤ p+2) (x : A.Row p) :
    N.slice p n (sign x) = sign (N.slice p n x) ∧
    A.vertical (p+1) (N.slice p n x) = N.slice p n (A.vertical p x) := by
  induction n with
  | zero =>
    simp only [slice,Finset.range_zero,Finset.sum_empty,AddMonoidHom.zero_apply,A.initialVertical]
    refine ⟨?_,trivial⟩
    funext i j k
    simp [sign]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨c,d⟩ := N.signedFace p n (by omega) x
    simp only [N.succ p n,AddMonoidHom.add_apply,verticalAdd,signAdd,a,b,c,d,and_self]

end Nerve
end KSKoszul
