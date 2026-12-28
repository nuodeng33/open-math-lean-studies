module

public import NineInterval
public import MatrixCertificates.Degree30Tools
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- The dyadic estimates of MatrixCertificates.IntervalBounds specialized to 512 fractional bits. -/
@[expose] public section

namespace MultiplicationBudget.Nine.Dyadic

open scoped Matrix
variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ
abbrev RI (n : ℕ) := Fin n → Fin n → I
abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def dotI (a b : Fin n → I) : I :=
  (List.ofFn fun j => a j*b j).foldr (·+·) 0

def rowBound (a : Fin n → I) : ℤ :=
  (List.ofFn fun j => (a j).bound).sum

def errI (r J : RI n) (i j : Fin n) : I :=
  (if i=j then 1 else 0) + -(dotI (r i) fun k=>J k j)

def dotR (a b : V n) := ∑ j, a j*b j

noncomputable def lin (r : RM n) : V n →ₗ[ℝ] V n := r.mulVecLin

theorem lin_apply (R : RM n) (v : V n) (i : Fin n) :
    lin R v i = dotR (R i) v := rfl

private theorem sumI_mem : ∀ {n : ℕ} (a : Fin n → I) (b : V n),
    (∀ j, (a j).Mem (b j)) →
      ((List.ofFn a).foldr (·+·) 0).Mem (∑ j, b j) := by
  intro n
  induction n with
  | zero => intro a b _; simpa using I.mem_zero
  | succ n ih =>
    intro a b h
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    exact (h 0).add (ih (fun j=>a j.succ) (fun j=>b j.succ) (fun j=>h j.succ))

theorem dot_mem {a b : Fin n → I} {v w : V n}
    (ha : ∀ j, (a j).Mem (v j)) (hb : ∀ j, (b j).Mem (w j)) :
    (dotI a b).Mem (dotR v w) :=
  sumI_mem _ _ (fun j=>(ha j).mul (hb j))

theorem abs_row_sum {a : Fin n → I} {v : V n} (ha : ∀ j, (a j).Mem (v j)) :
    (∑ j, |v j|) ≤ (rowBound a : ℝ)/(scale:ℝ) := by
  calc
    _ ≤ ∑ j, ((a j).bound : ℝ)/(scale:ℝ) :=
      Finset.sum_le_sum (fun j _=>(ha j).abs_le)
    _ = _ := by simp only [rowBound,List.sum_ofFn,Int.cast_sum,Finset.sum_div]

theorem err_mem {r J : RI n} {R S : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (i j : Fin n) : (errI r J i j).Mem ((1-R*S) i j) := by
  have hd : (if i=j then (1:I) else 0).Mem ((1 : RM n) i j) := by
    by_cases h : i=j <;> simp [h,Matrix.one_apply,I.mem_one,I.mem_zero]
  exact hd.add (dot_mem (hr i) (fun k=>hs k j)).neg

theorem correction_bound {r J : RI n} {R S : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (x z : V n) (i : Fin n) :
    |(lin (1-R*S) (x-z)) i| ≤
      ((rowBound (errI r J i) : ℝ)/(scale:ℝ)) * dist x z := by
  apply (Degree30Tools.secant_bound ((1-R*S) i) x z).trans
  exact mul_le_mul_of_nonneg_right (abs_row_sum (err_mem hr hs i)) dist_nonneg

/-- The rowwise two-point estimates required by the fixed-point theorem.
The target y cancels exactly. -/
theorem change_bound {X : Set (V n)} {F : V n → V n}
    {val : Fin n → I} {r J : RI n} {R : RM n}
    (hr : ∀ i j, (r i j).Mem (R i j))
    (hf : ∀ i, Covers X (⟨val i,J i⟩ : Jet n) (fun x=>F x i))
    (x z y : V n) (hx : x ∈ X) (hz : z ∈ X) (i : Fin n) :
    |(x i - lin R (F x-y) i) - (z i - lin R (F z-y) i)| ≤
      ((rowBound (errI r J i):ℝ)/(scale:ℝ)) * dist x z := by
  choose vals hs heq using fun k => (hf k).secant x hx z hz
  let S : RM n := vals
  have diff : F x - F z = lin S (x-z) := by
    funext j
    exact heq j
  have eqv : (x-lin R (F x-y))-(z-lin R (F z-y)) = lin (1-R*S) (x-z) := by
    calc
      _ = (x-z) - lin R (F x-F z) := by simp only [map_sub]; abel
      _ = _ := by
        rw [diff]
        change (x-z)-R *ᵥ (S *ᵥ (x-z)) = (1-R*S) *ᵥ (x-z)
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have ec := congrFun eqv i
  change |((x-lin R (F x-y))-(z-lin R (F z-y))) i| ≤ _
  rw [ec]
  exact correction_bound hr hs x z i

theorem dot_abs_bound {r : Fin n → I} {row v : V n} {η : ℝ}
    (hr : ∀ j, (r j).Mem (row j)) (hv : ∀ j, |v j| ≤ η) (hη : 0 ≤ η) :
    |dotR row v| ≤ ((rowBound r:ℝ)/(scale:ℝ))*η := by
  calc
    _ ≤ ∑ j, |row j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |row j| * η := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |row j|)*η := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_row_sum hr) hη

/-- Center displacement from one residual enclosure and a target radius. -/
theorem center_bound {r : RI n} {R : RM n} {C : Fin n → I}
    (hr : ∀ i j, (r i j).Mem (R i j)) (v e y : V n)
    (hc : ∀ j, (C j).Mem (v j-e j)) {η : ℝ} (hy : ∀ j, |e j-y j| ≤ η)
    (hη : 0 ≤ η) (i : Fin n) :
    |lin R (v-y) i| ≤ ((dotI (r i) C).bound:ℝ)/(scale:ℝ) +
      ((rowBound (r i):ℝ)/(scale:ℝ))*η := by
  have decomp : v-y = (v-e)+(e-y) := by abel
  rw [decomp,map_add,Pi.add_apply]
  exact (abs_add_le ..).trans (add_le_add (dot_mem (hr i) hc).abs_le
    (dot_abs_bound (hr i) hy hη))

/-- The same strict error bound certifies nonsingularity of the preconditioner. -/
theorem injective_of_error {r J : RI n} {R S : RM n} {K : ℝ}
    (hr : ∀ i j, (r i j).Mem (R i j)) (hs : ∀ i j, (J i j).Mem (S i j))
    (hk : K < 1) (hk0 : 0 ≤ K)
    (hrows : ∀ i, (rowBound (errI r J i):ℝ)/(scale:ℝ) ≤ K) :
    Function.Injective (lin R) := by
  have hcomp : Function.Injective ((lin R).comp (lin S)) := by
    intro x z hx
    have eqRS : R *ᵥ (S *ᵥ (x-z)) = 0 := by
      change lin R (lin S (x-z)) = 0
      simp only [map_sub, sub_eq_zero]
      exact hx
    have eqI : lin (1-R*S) (x-z) = x-z := by
      change (1-R*S) *ᵥ (x-z) = x-z
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,eqRS,sub_zero]
    have hh : dist x z ≤ K*dist x z := by
      apply (dist_pi_le_iff (mul_nonneg hk0 dist_nonneg)).mpr
      intro i
      rw [Real.dist_eq]
      have ec := correction_bound hr hs x z i
      rw [eqI] at ec
      exact ec.trans (mul_le_mul_of_nonneg_right (hrows i) dist_nonneg)
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=x) (y:=z)])
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hcomp y
  exact ⟨lin S v,hv⟩

end MultiplicationBudget.Nine.Dyadic
