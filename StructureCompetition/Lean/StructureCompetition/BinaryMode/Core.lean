module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Module

/-! Full real tensors with a two-dimensional mode. No symmetry of the three factors is assumed. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Domain (n : ℕ) := Vec 2 ⊗[ℝ] Vec n
abbrev Tensor (m n : ℕ) := Domain n →L[ℝ] Vec m

variable {m n : ℕ}

theorem finrank_vec (n : ℕ) : finrank ℝ (Vec n) = n := by simp [Vec]

theorem finrank_domain (n : ℕ) : finrank ℝ (Domain n) = 2*n := by
  rw [finrank_tensorProduct,finrank_vec,finrank_vec]

def standard (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Vec n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

section Hilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def energy (A : E →L[ℝ] F) : ℝ :=
  LinearMap.trace ℝ E ((LinearMap.adjoint A.toLinearMap).comp A.toLinearMap)

theorem energy_basis (A : E →L[ℝ] F) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    energy A = ∑ i, ‖A (b i)‖^2 := by
  rw [energy,LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
  rfl

theorem energy_nonneg (A : E →L[ℝ] F) : 0 ≤ energy A := by
  rw [energy_basis A (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem basis_at {d : ℕ} (hd : finrank ℝ E = d) (i : Fin d) {x : E} (hx : ‖x‖=1) :
    ∃ b : OrthonormalBasis (Fin d) ℝ E, b i=x := by
  let v : Fin d → E := fun _ => x
  have ho : Orthonormal ℝ (({i} : Set (Fin d)).domRestrict v) := by
    refine ⟨fun _ => hx,?_⟩
    intro a b ne
    exact (ne (Subsingleton.elim _ _)).elim
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (hd.trans (Fintype.card_fin d).symm)
  exact ⟨b,hb i rfl⟩

theorem continuous_energy : Continuous (fun A : E →L[ℝ] F => energy A) := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [energy_basis _ b]
  fun_prop

theorem energy_smul (r : ℝ) (A : E →L[ℝ] F) :
    energy (r • A) = r^2*energy A := by
  let b := stdOrthonormalBasis ℝ E
  rw [energy_basis _ b,energy_basis _ b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖r • A (b i)‖ ^ 2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem energy_zero_iff (A : E →L[ℝ] F) : energy A=0 ↔ A=0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [energy_basis _ b, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro h
    apply ContinuousLinearMap.coe_inj.mp
    apply b.toBasis.ext
    intro i
    have hz := h i (Finset.mem_univ _)
    simpa using hz
  · intro he
    simp [he]

end Hilbert

def frobenius (T : Tensor m n) := Real.sqrt (energy T)

def unitPairs (n : ℕ) : Set (Vec 2 × Vec n) :=
  Metric.sphere 0 1 ×ˢ Metric.sphere 0 1

def tests (T : Tensor m n) : Set ℝ :=
  (fun z : Vec 2 × Vec n => ‖T (z.1 ⊗ₜ[ℝ] z.2)‖) '' unitPairs n

def spectral (T : Tensor m n) := sSup (tests T)

def ratio (T : Tensor m n) := spectral T / frobenius T

def Feasible (T : Tensor m n) := spectral T ≤ 1

def OrthogonalMultiplication (T : Tensor m n) : Prop :=
  ∀ u v, ‖T (u ⊗ₜ[ℝ] v)‖ = ‖u‖*‖v‖

def Contact (T : Tensor m n) (u : Vec 2) (v : Vec n) : Prop :=
  ‖u‖=1 ∧ ‖v‖=1 ∧ ‖T (u ⊗ₜ[ℝ] v)‖=spectral T

theorem frobenius_sq (T : Tensor m n) : frobenius T ^ 2 = energy T :=
  Real.sq_sqrt (energy_nonneg T)

theorem frobenius_pos {T : Tensor m n} (ht : T≠0) : 0 < frobenius T :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (energy_nonneg T) (Ne.symm ((energy_zero_iff T).not.mpr ht)))

theorem in_unitPairs (u : Vec 2) (v : Vec n) :
    (u,v)∈unitPairs n ↔ ‖u‖=1 ∧ ‖v‖=1 := by
  simp [unitPairs]

theorem unitPairs_nonempty (hn : 0<n) : (unitPairs n).Nonempty :=
  ⟨((standard 2) 0,(standard n) ⟨0,hn⟩),
   (in_unitPairs _ _).mpr ⟨(standard 2).orthonormal.1 _,(standard n).orthonormal.1 _⟩⟩

theorem tests_compact (T : Tensor m n) : IsCompact (tests T) :=
  ((isCompact_sphere (0:Vec 2) 1).prod (isCompact_sphere (0:Vec n) 1)).image
    (T.continuous.comp TensorProduct.continuous_tmul).norm

theorem spectral_isGreatest (hn : 0<n) (T : Tensor m n) : IsGreatest (tests T) (spectral T) :=
  (tests_compact T).isGreatest_sSup ((unitPairs_nonempty hn).image _)

theorem exists_contact (hn : 0<n) (T : Tensor m n) : ∃ u v, Contact T u v := by
  obtain ⟨⟨u,v⟩,h,eq⟩ := (spectral_isGreatest hn T).1
  exact ⟨u,v,((in_unitPairs _ _).mp h).1,((in_unitPairs _ _).mp h).2,eq⟩

theorem test_le (T : Tensor m n) {u : Vec 2} {v : Vec n} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖T (u ⊗ₜ[ℝ] v)‖ ≤ spectral T :=
  le_csSup (tests_compact T).bddAbove ⟨(u,v),(in_unitPairs _ _).mpr ⟨hu,hv⟩,rfl⟩

theorem spectral_nonneg (hn : 0<n) (T : Tensor m n) : 0 ≤ spectral T := by
  obtain ⟨u,v,_,_,eq⟩ := exists_contact hn T
  exact (norm_nonneg _).trans_eq eq

theorem spectral_le_iff (hn : 0<n) (T : Tensor m n) (c : ℝ) :
    spectral T ≤ c ↔ ∀ u : Vec 2, ‖u‖=1 → ∀ v : Vec n, ‖v‖=1 → ‖T (u ⊗ₜ[ℝ] v)‖ ≤ c := by
  constructor
  · exact fun le _ hu _ hv => (test_le T hu hv).trans le
  intro h
  obtain ⟨u,v,hu,hv,eq⟩ := exists_contact hn T
  exact eq.symm.trans_le (h _ hu _ hv)

end
end StructureCompetition.BinaryMode
