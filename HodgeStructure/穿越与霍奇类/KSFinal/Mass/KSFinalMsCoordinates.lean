import KSFinalGArrays

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

abbrev Tensors (I : Type) (n : ℕ) := ArrayT I ℚ n
abbrev Index (I : Type) (n : ℕ) := Fin n → I

def put (i j : I) (p : Fin n) (x : Tensors I n) : Tensors I n :=
  fun t => if t p=i then x (Function.update t p j) else 0

def move (i j : I) (x : Tensors I n) : Tensors I n :=
  action (Matrix.single i j 1) x

def occurrences (t : Index I n) (i : I) :=
  (Finset.univ.filter (fun p => t p=i)).card

def dot (x y : Tensors I n) : ℚ := ∑ t, x t * y t
def size (x : Tensors I n) : ℚ := dot x x

theorem occ_sum (t : Index I n) : ∑ i, occurrences t i=n := by
  symm
  conv_lhs => rw [← Fintype.card_fin n,← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (f:=t) (fun _ _ => Finset.mem_univ _)

theorem occ_sumQ (t : Index I n) : ∑ i, (occurrences t i:ℚ)=(n:ℚ) := by
  exact_mod_cast occ_sum t

theorem single_slot (i j : I) (p : Fin n) (x : Tensors I n) :
    inSlot p (Matrix.single i j 1) x=put i j p x := by
  funext t
  by_cases h : t p=i
  · simp [inSlot,Matrix.single_apply,h,put]
  simp [inSlot,h,Ne.symm h,put]

theorem move_sum (i j : I) (x : Tensors I n) :
    move i j x=∑ p, put i j p x := by simp only [move,action,single_slot]

theorem diagonal (i : I) (x : Tensors I n) (t : Index I n) :
    move i i x t=(occurrences t i:ℚ)*x t := by
  have he (p : Fin n) : put i i p x t = if t p=i then x t else 0 := by
    rw [put]
    split
    next h =>
      rw [← h,Function.update_eq_self]
    rfl
  rw [move_sum,Finset.sum_apply]
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,occurrences]

theorem total_diagonal (x : Tensors I n) :
    ∑ i, move i i x = (n:ℚ) • x := by
  funext t
  simp only [Finset.sum_apply,diagonal,← Finset.sum_mul,occ_sumQ,Pi.smul_apply,smul_eq_mul]

omit [DecidableEq I] in
theorem dot_comm (x y : Tensors I n) : dot x y=dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq I] in
theorem dot_sub (x y z : Tensors I n) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem dot_sum {P : Type} [Fintype P] (x : Tensors I n) (y : P→Tensors I n) :
    dot x (∑ p, y p) = ∑ p, dot x (y p) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq I] in
theorem dot_scale (x y : Tensors I n) (a : ℚ) :
    dot x (a • y)=a*dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] in
theorem size_nonneg (x : Tensors I n) : 0≤size x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq I] in
theorem size_zero (x : Tensors I n) (h : size x=0) : x=0 := by
  funext t
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => mul_self_nonneg (x u))).mp h t (Finset.mem_univ _)
  exact (mul_eq_zero.mp he).elim id id

end Mass
end
end KSFinal
