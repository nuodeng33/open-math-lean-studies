module

public import TensorFrontiers.TR19.Small.Diagonal
public import TensorFrontiers.TR19.Small.PfaffianPlane
public import TensorFrontiers.TR19.Small.Singular
public import TensorFrontiers.TR19.Small.Skew

/-! Pair a fixed slice with a unit combination of the next two or four slices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped Matrix Classical

namespace TensorFrontiers.TR19.Small

open Five

variable {a b c d : ℕ}

private theorem unit_multiple {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ r : ℝ, vecSq (r • v) = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hp : 0 < vecSq v :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  refine ⟨(Real.sqrt (vecSq v))⁻¹,?_⟩
  rw [vecSq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem pencil_of_unit {A : Table a b c} (h : Feasible A)
    (i : Fin a) {u : Fin a → ℝ} (hu : vecSq u = 1) (hi : u i = 0) :
    PencilBound (lin (A i)) (lin (slice A u)) := by
  intro r s x
  have hx : vecSq (Pi.single i r + s • u) = r ^ 2 + s ^ 2 := by
    rw [← dot_self, add_dotProduct, dotProduct_add, dotProduct_add,
      single_dotProduct, single_dotProduct, dotProduct_single, dot_self, vecSq_smul, hu]
    simp [hi,sq]
  have he : slice A (Pi.single i r) = r • A i := by
    rw [slice, Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  have hh := h (Pi.single i r + s • u) x.ofLp
  rw [hx, slice_add, he, slice_smul, Matrix.vecMul_add,
    Matrix.vecMul_smul, Matrix.vecMul_smul] at hh
  rw [← Rigidity.sq_vec, ← Rigidity.sq_vec]
  change vecSq (r • (lin (A i) x).ofLp + s • (lin (slice A u) x).ofLp) ≤ _
  rw [lin_apply, lin_apply]
  exact hh

/-- The interval (i,j] supplies a pencil partner whose squared norm is at
least the last slice's squared norm, for every unit parameter. -/
private theorem interval_table {A : Table a b c} (h : Feasible A) (hd : Diagonal A)
    (i j : Fin a) (hij : j.val = i.val + d) :
    ∃ B : Table d b c, ∀ v, vecSq v = 1 →
      PencilBound (lin (A i)) (lin (slice B v)) ∧ matSq (A j) ≤ matSq (slice B v) := by
  let f (l : Fin d) : Fin a := ⟨i.val + 1 + l.val, by omega⟩
  have hf : Function.Injective f := by
    intro l l' he
    have hval := congrArg Fin.val he
    simp only [f] at hval
    omega
  refine ⟨A ∘ f,?_⟩
  intro v hv
  let u := Function.extend f v 0
  have hzero (l : Fin a) (hl : l ∉ Set.range f) : u l = 0 :=
    Function.extend_apply' (f := f) v 0 l hl
  have hu (l : Fin d) : u (f l) = v l := hf.extend_apply v 0 l
  have he : slice (A ∘ f) v = slice A u := by
    apply Fintype.sum_of_injective f hf
    · intro l hl
      rw [hzero l hl,zero_smul]
    intro l
    rw [hu]
    rfl
  have hsq : vecSq u = 1 := by
    rw [← hv]
    symm
    apply Fintype.sum_of_injective f hf
    · intro l hl
      simp [hzero l hl]
    intro l
    rw [hu]
  rw [he]
  constructor
  · apply pencil_of_unit h i hsq
    apply hzero
    rintro ⟨l,hl⟩
    have hval := congrArg Fin.val hl
    simp only [f] at hval
    omega
  rw [hd.sq]
  calc
    _ = ∑ l, u l ^ 2 * matSq (A j) := by rw [← Finset.sum_mul, ← vecSq, hsq, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hl
        have hle : f k ≤ j := by
          change i.val + 1 + k.val ≤ j.val
          omega
        exact mul_le_mul_of_nonneg_left (hd.sorted hle) (sq_nonneg _)
      rw [hzero l hl,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,zero_mul]

/-- Four subsequent slices suffice to force vanishing principal Pfaffians. -/
theorem pair_loss_five {A : Table a 5 c} (h : Feasible A) (hd : Diagonal A)
    (i j : Fin a) (hij : j.val = i.val + 4) :
    matSq (A i) + matSq (A j) ≤ (c : ℝ) + 2 := by
  obtain ⟨B,hB⟩ := interval_table h hd i j hij
  let L : Five.U →ₗ[ℝ] Five.M :=
    { toFun := fun v => A i * (slice B v)ᵀ
      map_add' := by
        intro v w
        rw [slice_add, Matrix.transpose_add, Matrix.mul_add]
      map_smul' := by
        intro r v
        rw [slice_smul, Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  obtain ⟨v,hv,hk⟩ := Five.field_obstruction L
  obtain ⟨r,hr⟩ := unit_multiple hv
  obtain ⟨hp,hm⟩ := hB _ hr
  have he : Five.kernel (L (r • v)) = 0 := by
    have hs : Five.kernel (r • L v) = r ^ 2 • Five.kernel (L v) :=
      congrArg WithLp.ofLp (Five.axis_smul r (L v))
    rw [map_smul,hs,hk,smul_zero]
  exact (add_le_add le_rfl hm).trans (pair_five hp he)

/-- In dimension two modulo four, two subsequent slices force a singular
alternating product. -/
theorem pair_loss_even {A : Table a b c} (h : Feasible A) (hd : Diagonal A)
    (hb : b % 4 = 2) (i j : Fin a) (hij : j.val = i.val + 2) :
    matSq (A i) + matSq (A j) ≤ (c : ℝ) + b - 2 := by
  obtain ⟨B,hB⟩ := interval_table h hd i j hij
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin b) (Fin b) ℝ :=
    { toFun := fun v => cross (A i) (slice B v)
      map_add' := by
        intro v w
        simp only [slice_add, cross, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := by
        intro r v
        simp only [slice_smul, cross, Matrix.transpose_smul, Matrix.mul_smul,
          Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  obtain ⟨v,hv,x,hx,hker⟩ := alternating_singular hb L (fun _ => cross_skew _ _)
  obtain ⟨r,hr⟩ := unit_multiple hv
  obtain ⟨hp,hm⟩ := hB _ hr
  have he : L (r • v) *ᵥ x = 0 := by
    rw [map_smul, Matrix.smul_mulVec, hker, smul_zero]
  exact (add_le_add le_rfl hm).trans (singular_pair (by omega) hp hx he)

end TensorFrontiers.TR19.Small
