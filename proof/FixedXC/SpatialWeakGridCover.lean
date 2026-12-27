module

public import FixedXC.SpatialWeakGridCount
import Mathlib.Algebra.BigOperators.Fin

/-! Arbitrary signed four-coordinate models cannot avoid the
paraboloid-grid obstruction by changing coordinates on each chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

variable {d m n t : ℕ} {l u : Fin n} {J : Type}

/-- Under right multiplication by a square matrix, the signed tests
of support all change by the same determinant. -/
theorem EndSigns.right {P Q : Fin n → Row (d+1)} (h : EndSigns P l u)
    (T : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (ht : Matrix.of Q = Matrix.of P * T) :
    EndSigns Q l u := by
  intro e hl hu hs
  have he (i : Fin n) : frontDet Q e i = frontDet P e i * T.det := by
    unfold frontDet
    rw [← Matrix.det_mul]
    exact congrArg Matrix.det (by
      ext j k
      exact congrFun (congrFun ht ((Fin.cons i e : Fin (d+1) → Fin n) j)) k)
  by_cases hz : T.det = 0
  · simp [he,hz]
  have hp : SupportingRows P e := by
    rcases hs with hs | hs <;> rcases lt_or_gt_of_ne hz with hT | hT
    · exact Or.inr fun i => nonpos_of_mul_nonneg_left ((hs i).trans_eq (he i)) hT
    · exact Or.inl fun i => nonneg_of_mul_nonneg_left ((hs i).trans_eq (he i)) hT
    · exact Or.inl fun i => nonneg_of_mul_nonpos_left ((he i).symm.trans_le (hs i)) hT
    · exact Or.inr fun i => nonpos_of_mul_nonpos_left ((he i).symm.trans_le (hs i)) hT
  rw [he,he,mul_mul_mul_comm]
  exact mul_nonpos_of_nonpos_of_nonneg (h e hl hu hp) (mul_self_nonneg _)

/-- All valid tests on the original data recover the homogeneous
coordinate matrix on any sublist. -/
theorem recover_rows (p : Fin n → Point d) (v : Fin m → Fin n) (Q : Fin m → Row (d+1))
    (hm : ∀ j : Test p, ∃ c, ∀ i, testColumn p (v i) j = eval (Q i) c) :
    ∃ T : Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      Matrix.of (homogenize (p ∘ v)) = Matrix.of Q * T := by
  have constant (c : ℝ) (hc : 0 ≤ c) : ∃ a, ∀ i, c = eval (Q i) a := by
    obtain ⟨a,ha⟩ := hm ⟨(0,c),fun i => by simp [hc]⟩
    exact ⟨a,fun i => by simpa [testColumn] using ha i⟩
  have column (j : Fin (d+1)) : ∃ a, ∀ i, homogenize (p ∘ v) i j = eval (Q i) a := by
    cases j using Fin.cases with
    | zero => exact constant _ zero_le_one
    | succ j =>
      let M := ∑ i, |p i j|
      have hn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨b,hb⟩ := constant M hn
      let f : Point d →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
      have hp (i) : 0 ≤ f (p i) + M := by
        change 0 ≤ p i j + M
        have hh : |p i j| ≤ M :=
          Finset.single_le_sum (f := fun k => |p k j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        linarith only [neg_le_abs (p i j),hh]
      obtain ⟨a,ha⟩ := hm ⟨(f,M),hp⟩
      refine ⟨a-b,fun i => ?_⟩
      have he : p (v i) j + M = eval (Q i) a := ha i
      change p (v i) j = ∑ k, Q i k * (a k-b k)
      simp only [mul_sub,Finset.sum_sub_distrib]
      change p (v i) j = eval (Q i) a - eval (Q i) b
      rw [← he,← hb,add_sub_cancel_right]
  choose a ha using column
  refine ⟨Matrix.of fun i j => a j i,?_⟩
  ext i j
  exact ha j i

/-- A row model with two supporting endpoints. The test coefficients
are signed and free. On an empty row list there is no endpoint test. -/
def EndModel (M : Fin n → J → ℝ) : Prop :=
  ∃ Q : Fin n → Row 4, (∀ l u : Fin n, l.val = 0 → u.val+1 = n → EndSigns Q l u) ∧
    ∀ j : J, ∃ c, ∀ i, M i j = eval (Q i) c

def EndCharts (M : Fin n → J → ℝ) (t : ℕ) : Prop :=
  ∃ (k : Fin t → ℕ) (e : ∀ a, Fin (k a) → Fin n),
    Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2) ∧
    ∀ a, EndModel (M ∘ e a)

theorem WeakCharts.endCharts {M : Fin n → J → ℝ} (h : WeakCharts M t) : EndCharts M t := by
  obtain ⟨k,e,h,he⟩ := h
  refine ⟨k,e,h,fun a => ?_⟩
  obtain ⟨Q,hQ,hc⟩ := he a
  exact ⟨Q,fun _ _ _ _ => hQ.endSigns (by decide : Odd 3) _ _,hc⟩

namespace Grid

variable {N : ℕ} {k : Fin t → ℕ} {q : Fin n → Index N} {e : ∀ a, Fin (k a) → Fin n}

theorem model_card (q : Fin n → Index N) (v : Fin m → Fin n)
    (h : EndModel (testColumn (point ∘ q) ∘ v)) :
    (Finset.univ.image (q ∘ v)).card ≤ 12*N := by
  by_cases hm : 0 < m
  · obtain ⟨Q,hQ,hc⟩ := h
    obtain ⟨T,hT⟩ := recover_rows (point ∘ q) v Q hc
    change Matrix.of (homogenize (point ∘ (q ∘ v))) = _ at hT
    rw [hom] at hT
    let l : Fin m := ⟨0,hm⟩
    let u : Fin m := ⟨m-1,by omega⟩
    have hu : u.val+1 = m := by change m-1+1=m; omega
    exact card_ends rfl hu ((hQ l u rfl hu).right T hT)
  obtain rfl : m = 0 := by omega
  simp

theorem covered (hq : Function.Surjective q)
    (he : Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2)) :
    N*N ≤ ∑ a, (Finset.univ.image (q ∘ e a)).card := by
  let U (a : Fin t) := Finset.univ.image (q ∘ e a)
  have hh : Finset.univ ⊆ Finset.univ.biUnion U := by
    intro x _
    obtain ⟨i,rfl⟩ := hq x
    obtain ⟨⟨a,j⟩,hj⟩ := he i
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j,Finset.mem_univ _,congrArg q hj⟩⟩
  simpa [Index,U] using (Finset.card_le_card hh).trans Finset.card_biUnion_le

/-- The count is independent of repetitions, overlap, and local
changes of signed coordinates. -/
theorem end_lower (hq : Function.Surjective q)
    (h : EndCharts (testColumn (point ∘ q)) t) : N ≤ 12*t := by
  obtain ⟨k,e,he,h⟩ := h
  by_cases hN : 0 < N
  · apply Nat.le_of_mul_le_mul_right _ hN
    apply (covered hq he).trans
    apply (Finset.sum_le_sum (fun a _ => model_card q (e a) (h a))).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact (show t*(12*N) = 12*t*N by ring).le
  omega

theorem weak_lower (hq : Function.Surjective q)
    (h : WeakCharts (testColumn (point ∘ q)) t) : N ≤ 12*t :=
  end_lower hq h.endCharts

/-- Even a nonuniform distribution of chart sizes cannot keep the
sum of the square roots of the sizes below the N^(3/2) scale. -/
theorem root_cost (hq : Function.Surjective q)
    (he : Function.Surjective (fun x : Σ a, Fin (k a) => e x.1 x.2))
    (h : ∀ a, EndModel (testColumn (point ∘ q) ∘ e a)) :
    (N : ℝ)^2 ≤ Real.sqrt (12 * (N : ℝ)) * ∑ a, Real.sqrt ↑(k a) := by
  let z a := (Finset.univ.image (q ∘ e a)).card
  have hh : (N : ℝ)^2 ≤ ∑ a, (z a : ℝ) := by
    rw [← Nat.cast_sum,sq]
    exact_mod_cast covered hq he
  apply hh.trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₁ : (z a : ℝ) ≤ 12 * (N : ℝ) := by exact_mod_cast model_card q _ (h a)
  have h₂ : z a ≤ k a := by
    simpa using (Finset.card_image_le (f := q ∘ e a) (s := Finset.univ))
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.sqrt_mul_self (Nat.cast_nonneg (z a))).symm.le.trans
    (Real.sqrt_le_sqrt (mul_le_mul h₁ (Nat.cast_le.mpr h₂) (by positivity) (by positivity)))

/-- All points on one vertical grid line lie in a common affine plane. -/
theorem weak_line (a : Fin N) (v : Fin m → Index N) (hv : ∀ i, (v i).1 = a) :
    WeakOrder (lift ∘ v) := by
  let f := dotForm ![-(a.val:ℝ),1,0,0]
  have val (x y : ℝ) : f (row x y) = x - a.val := by
    change ∑ i, row x y i * (![-(a.val:ℝ),1,0,0] : Row 4) i = _
    rw [Fin.sum_univ_four]
    simp [row,sub_eq_add_neg,add_comm]
  apply weak_of_flat f _ (row (a.val+1) 0)
  · rw [val]
    norm_num
  intro i
  rw [Function.comp_apply,lift,val,hv,sub_self]

/-- A matching-order cover using N planar charts. -/
theorem weak_upper (hq : Function.Bijective q) : WeakCharts (testColumn (point ∘ q)) N := by
  let r := Equiv.ofBijective q hq
  let e (a i : Fin N) := r.symm (a,i)
  apply (weakCharts_iff _).mpr
  refine ⟨fun _ => N,e,?_,fun a => ?_⟩
  · intro i
    exact ⟨⟨(r i).1,(r i).2⟩,r.symm_apply_apply i⟩
  change WeakOrder (homogenize (point ∘ (q ∘ e a)))
  rw [hom]
  apply weak_line a
  intro i
  exact congrArg Prod.fst (r.apply_symm_apply (a,i))

theorem end_upper (hq : Function.Bijective q) : EndCharts (testColumn (point ∘ q)) N :=
  (weak_upper hq).endCharts

end Grid
end FixedXC.Spatial
