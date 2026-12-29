module

public import LogRank.PhaseGramSeries

/-! A finite sum of rank-one product matrices with nonnegative weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Finset
open scoped ComplexOrder
variable {X Y : Type}

abbrev CellMatrix (X Y : Type) := Matrix (X × Y) (X × Y) ℂ

def atom (u : X → ℂ) (v : Y → ℂ) : CellMatrix X Y :=
  Matrix.of fun i j => (u i.1 * v i.2) * star (u j.1 * v j.2)

def Separable (A : CellMatrix X Y) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (u : J → X → ℂ) (v : J → Y → ℂ),
    (∀ i, 0 ≤ w i) ∧ A = ∑ i, w i • atom (u i) (v i)

theorem atom_sep (u : X → ℂ) (v : Y → ℂ) : Separable (atom u v) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => u, fun _ => v,
    fun _ => zero_le_one, ?_⟩
  simp

variable {A B : CellMatrix X Y}

theorem Separable.add (ha : Separable A) (hb : Separable B) : Separable (A+B) := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := ha
  obtain ⟨K, _, c, s, t, hc, rfl⟩ := hb
  refine ⟨J ⊕ K, inferInstance, Sum.elim w c, Sum.elim u s, Sum.elim v t,
     fun i => Sum.rec (motive := fun j => 0 ≤ Sum.elim w c j) hw hc i, ?_⟩
  simp [Fintype.sum_sum_type]

theorem Separable.smul (ha : Separable A) {s : ℝ} (hs : 0 ≤ s) : Separable (s • A) := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := ha
  refine ⟨J, inferInstance, fun i => s * w i, u, v, fun i => mul_nonneg hs (hw i), ?_⟩
  simp only [smul_sum, mul_smul]

theorem Separable.hadamard (ha : Separable A) (hb : Separable B) :
    Separable (A ⊙ B) := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := ha
  obtain ⟨K, _, c, s, t, hc, rfl⟩ := hb
  refine ⟨J × K, inferInstance, fun i => w i.1 * c i.2,
    fun i => u i.1 * s i.2, fun i => v i.1 * t i.2,
    fun i => mul_nonneg (hw _) (hc _), ?_⟩
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, atom,
    Matrix.of_apply, Pi.mul_apply, Complex.real_smul, Complex.ofReal_mul, star_mul,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ones_sep : Separable (Matrix.of fun (_ _ : X × Y) => (1 : ℂ)) := by
  simpa [atom] using atom_sep (fun _ : X => 1) (fun _ : Y => 1)

theorem Separable.entryPow (ha : Separable A) (d : ℕ) :
    Separable (Matrix.of fun i j => A i j ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using (ones_sep (X := X) (Y := Y))
  | succ d ih =>
      convert ih.hadamard ha using 1
      ext i j
      simp [pow_succ]

def transposeSecond (A : CellMatrix X Y) : CellMatrix X Y :=
  Matrix.of fun u v => A (u.1,v.2) (v.1,u.2)

theorem Separable.transposeSecond (ha : Separable A) :
    Separable (PhaseGram.transposeSecond A) := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := ha
  refine ⟨J, inferInstance, w, u, fun i => star (v i), hw, ?_⟩
  ext i j
  simp only [PhaseGram.transposeSecond, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, atom, Pi.star_apply, star_mul, star_star]
  exact sum_congr rfl fun _ _ => by congr 1; ring

theorem Separable.posSemidef (ha : Separable A) : A.PosSemidef := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := ha
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.PosSemidef.smul _ (hw i)
  exact posSemidef_vecMulVec_self_star (fun p : X × Y => u i p.1 * v i p.2)

end LogRank.PhaseGram
