import DropUnion.TaylorDropModel

/-! Chapter 4 §4.7. The first n columns and first n Taylor rows give
the actual prefix flags, with n equal to the number of products plus two.
The norm in these finite-dimensional estimates is the supremum norm. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Polynomial MatrixCertificates.Dyadic
open scoped Matrix
noncomputable section

def cut {n : ℕ} (h : n ≤ 7) (T : RI 7) : RI n :=
  fun i j => T ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

def regular {n : ℕ} (T : RI n) (r : Fin n → Fin n → ℤ) : Prop :=
  (∀ i, rowBound (errI (fun k j => I.point (r k j)) T i) ≤ scale / 2) ∧
  (∀ i, rowBound (fun j => I.point (r i j)) ≤ 600 * scale)

def readInts {n : ℕ} (rows : List (List ℤ)) (i j : Fin n) : ℤ :=
  (rows[i.val]?.getD [])[j.val]?.getD 0

def certified (s : Rank32.Shape) (d : Cubic32.Box) (n : ℕ) (hn : n ≤ 7) : Prop :=
  ∃ r, regular (cut hn (J7Box s d)) r

def columns (s : Rank32.Shape) (p : Fin 35 → ℝ) {n : ℕ} (h : n ≤ 7) (j : Fin n) : ℝ[X] :=
  wirePolyBasis35 s p ⟨j.val,by omega⟩

def evaluateLow (s : Rank32.Shape) (p : Fin 35 → ℝ) {n : ℕ} (h : n ≤ 7) : V n →ₗ[ℝ] V n :=
  lin (fun i j => (columns s p h j).coeff i.val)

def boundedBasis (s : Rank32.Shape) (p : Fin 35 → ℝ) {n : ℕ}
    (hn : n ≤ 7) (U : Fin n → ℝ[X]) : Prop :=
  (∀ m, U m ∈ Submodule.span ℝ (Set.range (columns s p hn))) ∧
  (∀ m, HasCap 32 (U m)) ∧
  (∀ m i : Fin n, (U m).coeff i.val = if i = m then 1 else 0) ∧
  (∀ m, ∀ k : Fin 33, |(U m).coeff k.val| ≤ 42000)

theorem boundedInverse {n : ℕ} {T : RI n} {r : Fin n → Fin n → ℤ}
    {S : RM n} (hreg : regular T r) (hs : ∀ i j, (T i j).Mem (S i j)) :
    Function.Bijective (lin S) ∧ ∀ c : V n, ‖lin S c‖ ≤ 1 → ‖c‖ ≤ 1200 := by
  let R : RM n := fun i j => Cubic32.scaled (r i j)
  let rI : RI n := fun i j => I.point (r i j)
  have hr : ∀ i j, (rI i j).Mem (R i j) := fun _ _ => I.mem_point _
  have hrows (i : Fin n) : (rowBound (errI rI T i) : ℝ) / (scale : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ I.scale_pos).mpr
    have hb : (rowBound (errI rI T i) : ℝ) ≤ ((scale / 2 : ℤ) : ℝ) := by
      exact_mod_cast hreg.1 i
    exact hb.trans (by norm_num [scale])
  have lower (v : V n) : ‖v‖ ≤ 2 * ‖lin R (lin S v)‖ := by
    have he : lin (1 - R * S) v = v - lin R (lin S v) := by
      change (1 - R * S) *ᵥ v = v - R *ᵥ (S *ᵥ v)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hc : ‖v - lin R (lin S v)‖ ≤ 1/2 * ‖v‖ := by
      rw [← he]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have h := (correction_bound hr hs v 0 i).trans
        (mul_le_mul_of_nonneg_right (hrows i) dist_nonneg)
      simpa only [sub_zero, dist_zero_right] using h
    have ht : ‖v‖ ≤ ‖v - lin R (lin S v)‖ + ‖lin R (lin S v)‖ := by
      simpa using norm_add_le (v - lin R (lin S v)) (lin R (lin S v))
    linarith only [ht,hc]
  have hinj : Function.Injective (lin S) := by
    intro x y he
    have h := lower (x-y)
    rw [map_sub,he,sub_self,map_zero,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  refine ⟨⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩,?_⟩
  intro c hc
  have hR : ‖lin R (lin S c)‖ ≤ 600 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    rw [Real.norm_eq_abs,lin_apply]
    have hc' : ∀ j, |lin S c j| ≤ 1 := by
      intro j
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans hc
    have hd := dot_abs_bound (hr i) hc' zero_le_one
    rw [mul_one] at hd
    apply hd.trans
    apply (div_le_iff₀ I.scale_pos).mpr
    exact_mod_cast hreg.2 i
  linarith only [lower c,hR]

theorem all_rows {s : Rank32.Shape} {d : Cubic32.Box}
    {n : ℕ} {hn : n ≤ 7} (h : certified s d n hn)
    (hcoeff : ∀ j : Fin 7, ∀ k : Fin 33,
      (basis7EntryShape s (fun r => (Cubic32.inputJet d r).val) j k.val).bound ≤ 5*scale)
    {w : V 33} (hw : w ∈ Cubic32.domain d) :
    Function.Bijective (evaluateLow s (Cubic32.par d w) hn) ∧
      ∃ U, boundedBasis s (Cubic32.par d w) hn U := by
  obtain ⟨r,hr⟩ := h
  let p := Cubic32.par d w
  let z := fun k => (Cubic32.inputJet d k).val
  have hz : ∀ k, (z k).Mem (p k) := fun k => (Cubic32.input_cover d k).value w hw
  have hb (j : Fin n) (k : ℕ) :
      (basis7EntryShape s z ⟨j.val,by omega⟩ k).Mem ((columns s p hn j).coeff k) := by
    change (basis7EntryShape s z ⟨j.val,by omega⟩ k).Mem
      ((wirePolyBasis35 s p ⟨j.val, by omega⟩).coeff k)
    rw [← basis7EntryShape_actual s p ⟨j.val,by omega⟩ k]
    exact basis7EntryShape_rel I.Mem I.mem_zero I.mem_one
      (fun {_ _ _ _} h1 h2 => h1.add h2) (fun {_ _ _ _} h1 h2 => h1.mul h2)
      s z p hz _ k
  let S : RM n := fun i j => (columns s p hn j).coeff i.val
  obtain ⟨he,hu⟩ := boundedInverse (S:=S) hr (fun i j => hb j i.val)
  refine ⟨he,?_⟩
  let e (m i : Fin n) : ℝ := if i=m then 1 else 0
  choose c hc using fun m => he.2 (e m)
  have hc' (m : Fin n) : ‖c m‖ ≤ 1200 := by
    apply hu
    rw [hc]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    dsimp [e]
    split_ifs <;> simp
  refine ⟨fun m => ∑ j : Fin n, c m j • columns s p hn j,?_,?_,?_,?_⟩
  · intro m
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro m
    obtain ⟨_, hle32, htri⟩ := wirePolyBasis35_triangular s p
    intro k hk
    rw [coeff_sum_finset]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [poly_coeff_smul,columns,
      (htri ⟨j.val,by omega⟩).1 k (lt_of_le_of_lt (hle32 _) hk),mul_zero]
  · intro m i
    rw [coeff_sum_finset]
    have hlin := congrFun (hc m) i
    rw [lin_apply] at hlin
    unfold dotR at hlin
    change _ = e m i
    rw [← hlin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [poly_coeff_smul,mul_comm]
  intro m k
  rw [coeff_sum_finset]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1200:ℝ) * 5 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [poly_coeff_smul,abs_mul]
      have hnorm : |c m j| ≤ 1200 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ _).trans (hc' m)
      have hsmall : |(columns s p hn j).coeff k.val| ≤ 5 := by
        apply (hb j k.val).abs_le.trans
        apply (div_le_iff₀ I.scale_pos).mpr
        exact_mod_cast hcoeff ⟨j.val,by omega⟩ k
      exact mul_le_mul hnorm hsmall (abs_nonneg _) (by norm_num)
    _ ≤ 42000 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h7 : (n : ℝ) ≤ 7 := by exact_mod_cast hn
      linarith only [h7]

#print axioms cut
#print axioms regular
#print axioms readInts
#print axioms certified
#print axioms columns
#print axioms evaluateLow
#print axioms boundedBasis
#print axioms boundedInverse
#print axioms all_rows
end
end MultiplicationBudget.DropUnion.LowFlags
