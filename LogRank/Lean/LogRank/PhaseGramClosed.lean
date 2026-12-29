module

public import LogRank.PhaseGramNormalize

/-! Limit closure of the finite product decompositions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Finset Filter
open scoped Topology

variable {X Y : Type} [Fintype X] [Fintype Y]

def atoms (X Y : Type) [Fintype X] [Fintype Y] : Set (CellMatrix X Y) :=
  (fun p : (X → ℂ) × (Y → ℂ) => atom p.1 p.2) ''
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)

theorem atom_mem {u : X → ℂ} {v : Y → ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    atom u v ∈ atoms X Y :=
  ⟨(u,v), ⟨by simpa using hu, by simpa using hv⟩, rfl⟩

theorem atoms_compact : IsCompact (atoms X Y) := by
  unfold atoms
  apply IsCompact.image
  · exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply continuous_matrix
  intro i j
  simp only [atom, Matrix.of_apply]
  fun_prop

theorem sep_of_hull {A : CellMatrix X Y} (h : A ∈ convexHull ℝ (atoms X Y)) :
    Separable A := by
  obtain ⟨J, _, w, z, hw, _, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hx (i : J) : ∃ (u : X → ℂ) (v : Y → ℂ), atom u v = z i := by
    obtain ⟨p, _, hp⟩ := hz i
    exact ⟨p.1, p.2, hp⟩
  choose u v heq using hx
  exact ⟨J, inferInstance, w, u, v, hw, by simpa only [heq] using he.symm⟩

theorem Separable.mass_nonneg {A : CellMatrix X Y} (h : Separable A) :
    0 ≤ mass A := by
  obtain ⟨J, _, w, u, v, hw, rfl⟩ := h
  rw [mass_decomp]
  apply sum_nonneg
  intro i _
  rw [mass_atom]
  exact mul_nonneg (hw i) (mul_nonneg (energy_nonneg _) (energy_nonneg _))

theorem Separable.in_hull {A : CellMatrix X Y} (h : Separable A) :
    (1 + mass A)⁻¹ • A ∈ convexHull ℝ (atoms X Y) := by
  have hm : 0 < 1 + mass A := add_pos_of_pos_of_nonneg zero_lt_one h.mass_nonneg
  obtain ⟨J, _, w, u, v, hw, he⟩ := h
  let f : Unit ⊕ J → ℝ :=
    Sum.elim (fun _ => 1) (fun i => w i * mass (atom (u i) (v i)))
  let z : Unit ⊕ J → CellMatrix X Y :=
    Sum.elim (fun _ => 0) (fun i => atom (unitPart (u i)) (unitPart (v i)))
  have hs : ∑ i, f i = 1 + mass A := by
    rw [he, mass_decomp]
    simp [f, Fintype.sum_sum_type]
  apply mem_convexHull_of_exists_fintype (fun i => (1 + mass A)⁻¹ * f i) z
  · intro i
    apply mul_nonneg (inv_nonneg.mpr hm.le)
    cases i with
    | inl => exact zero_le_one
    | inr j =>
        change 0 ≤ w j * mass _
        exact mul_nonneg (hw j) (atom_sep _ _).mass_nonneg
  · rw [← mul_sum, hs, inv_mul_cancel₀ hm.ne']
  · intro i
    cases i with
    | inl =>
        refine ⟨(0,0), ⟨by simp, by simp⟩, ?_⟩
        ext i j
        simp [z, atom]
    | inr j => exact atom_mem (unitPart_le _) (unitPart_le _)
  · simp only [mul_smul, ← smul_sum]
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [f, z, Sum.elim_inl, Sum.elim_inr, smul_zero, sum_const_zero, zero_add,
      mul_smul, atom_unitPart]
    exact he.symm

theorem separable_of_tendsto {A : ℕ → CellMatrix X Y} {B : CellMatrix X Y}
    (hs : ∀ n, Separable (A n)) (h : Tendsto A atTop (𝓝 B)) :
    Separable B := by
  have hm : Continuous (mass (X := X) (Y := Y)) := by
    unfold mass
    fun_prop
  have ht := (hm.tendsto _).comp h
  have hb : 0 ≤ mass B := ge_of_tendsto ht (Eventually.of_forall fun n => (hs n).mass_nonneg)
  have hp : 0 < 1 + mass B := by positivity
  have hc := (compact_hull (atoms_compact (X := X) (Y := Y))).isClosed
  have hd : (1 + mass B)⁻¹ • B ∈ convexHull ℝ (atoms X Y) :=
    hc.mem_of_tendsto (((tendsto_const_nhds.add ht).inv₀ hp.ne').smul h)
      (Eventually.of_forall fun n => (hs n).in_hull)
  simpa only [smul_inv_smul₀ hp.ne'] using (sep_of_hull hd).smul hp.le

end LogRank.PhaseGram
