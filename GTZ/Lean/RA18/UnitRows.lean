module

public import RA18.TightMin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A least-rank obstruction can be represented by unit rows.
Contact vectors give a positive definite quadratic form with the same
value on each original row. No row-dependent rescaling is used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}
open scoped Classical

omit [Fintype ι] in
theorem rows_as_unit {κ : Type} [Fintype κ] (X : Matrix κ (Fin r) ℝ)
    (hi : Function.Injective X.mulVec) (h : ∀ i, sq (X *ᵥ A i) = 1) :
    ∃ C : Frame r r, IsUnit C ∧ ∀ i, sq ((A * C) i) = 1 := by
  let e := (Fintype.equivFin κ).symm
  let B : Frame (Fintype.card κ) r := X.submatrix e id
  have hb : Function.Injective B.mulVec := by
    intro x y he
    apply hi
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  obtain ⟨U,hU,C,hc,_⟩ := whiten B hb
  have hu : Function.Injective C.mulVec := by
    intro x y he
    apply hb
    rw [hc,← mulVec_mulVec,← mulVec_mulVec,he]
  have hs : IsUnit C := mulVec_injective_iff_isUnit.mp hu
  refine ⟨Cᵀ,?_,fun i => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hs
  have h₁ : sq (B *ᵥ A i) = sq (X *ᵥ A i) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have h₂ : (A*Cᵀ) i = C *ᵥ A i := by
    funext j
    change (A i ⬝ᵥ C j) = C j ⬝ᵥ A i
    exact dotProduct_comm _ _
  rw [h₂,← isometry_sq hU, mulVec_mulVec,← hc,h₁,h]

theorem witness_full (hm : Minimum A w) (hr : 1 ≤ r)
    {p : ↥(tightSets A w) → ℝ} (hp : ∀ S, 0 < p S) :
    Function.Injective (scaled (Matrix.of fun S => pickNull hm S) p).mulVec := by
  intro x y h
  by_contra hn
  let M : Matrix ↥(tightSets A w) (Fin r) ℝ := Matrix.of fun S => pickNull hm S
  have hs : scaled M p *ᵥ (x-y) = 0 := by
    change scaled M p *ᵥ x = scaled M p *ᵥ y at h
    rw [mulVec_sub,h,sub_self]
  have he : Nonempty ι := Fintype.card_pos_iff.mp <| by
    have hi := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) hm.full
    rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_pi] at hi
    exact hr.trans hi
  obtain ⟨i⟩ := he
  obtain ⟨T,hT,hv⟩ := contact_spans hm i (sub_ne_zero.mpr hn)
  let S : ↥(tightSets A w) := ⟨T,mem_tight.mpr ⟨hT.card,fun z => sub_nonneg.mp (hT.psd z)⟩⟩
  obtain ⟨hx,hz⟩ := pickNull_ok hm S
  have hu := congrFun hs S
  rw [scaled_apply,Pi.zero_apply] at hu
  apply hv _ hx hz
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp hu).resolve_left (Real.sqrt_pos.mpr (hp S)).ne'

theorem TightMin.units (hm : TightMin A w) (hr : 1 ≤ r) :
    ∃ C : Frame r r, IsUnit C ∧ ∀ i, sq ((A*C) i) = 1 := by
  obtain ⟨p,hp,he⟩ := prices hm
  apply rows_as_unit _ (witness_full hm.toMinimum hr hp)
  intro i
  rw [scaled_sq _ hp]
  refine Eq.trans ?_ (he i)
  refine sum_congr rfl fun S _ => ?_
  change p S * (pickNull hm.toMinimum S ⬝ᵥ A i)^2 =
    p S * (A i ⬝ᵥ pickNull hm.toMinimum S)^2
  rw [dotProduct_comm]


theorem moment_zero_iff (A : Matrix ι (Fin r) ℝ) (v : ι → ℝ) :
    ∑ i, v i • moment A i = 0 ↔ Aᵀ * diagonal v * A = 0 := by
  have he (j k : Fin r) : (∑ i, v i • moment A i) (Sym2.mk j k) =
      (Aᵀ * diagonal v * A) j k := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,transpose_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,moment,Sym2.lift_mk]
    exact sum_congr rfl fun i _ => by ring
  constructor
  · intro h
    ext j k
    rw [← he,h]
    rfl
  intro h
  funext z
  refine Sym2.inductionOn z fun j k => ?_
  rw [he,h]
  rfl

theorem independent_right {C : Frame r r} (hc : IsUnit C)
    (ha : LinearIndependent ℝ (moment A)) : LinearIndependent ℝ (moment (A*C)) := by
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro v hv
  apply ha v
  rw [moment_zero_iff] at hv ⊢
  have he : Cᵀ * (Aᵀ * diagonal v * A) * C = 0 := by
    rw [transpose_mul] at hv
    simp only [Matrix.mul_assoc] at hv ⊢
    exact hv
  have ht := (Matrix.isUnit_iff_isUnit_det C).mp hc
  have hs : IsUnit Cᵀ.det := by rwa [det_transpose]
  have hg := congrArg (fun Z => Cᵀ⁻¹ * Z * C⁻¹) he
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ hs,Matrix.one_mul,
    Matrix.mul_zero,Matrix.zero_mul] at hg
  rwa [Matrix.mul_assoc _ C,mul_nonsing_inv _ ht,Matrix.mul_one] at hg

theorem Minimum.change {C : Frame r r} (hm : Minimum A w) (hc : IsUnit C) :
    Minimum (A*C) w := by
  refine ⟨?_,hm.pos,?_,hm.least⟩
  · intro x y h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact mulVec_injective_of_isUnit hc (hm.full h)
  intro S hs
  obtain ⟨x,hx,hg⟩ := hm.lost S hs
  obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr hc x
  change C *ᵥ y = x at hy
  refine ⟨y,fun hz => hx (by rw [← hy,hz,mulVec_zero]),?_⟩
  simpa only [gap,cost,← mulVec_mulVec,hy] using hg

theorem Extremal.unit_partner {A : Frame n r} {w : Fin n → ℝ} (he : Extremal A w) :
    ∃ v : Fin n → ℝ, ∃ C : Frame r r, ∑ i, v i = ∑ i, w i ∧ IsUnit C ∧
      Extremal (A*C) v ∧ ∀ i, sq ((A*C) i) = 1 := by
  obtain ⟨v,hm,hv⟩ := tighten he.minimum
  obtain ⟨C,hc,hu⟩ := hm.units he.posRank
  exact ⟨v,C,hv,hc,⟨he.posRank,he.smaller,he.lower,he.upper,
    independent_right hc he.independent,hv.trans_lt he.budget,hm.toMinimum.change hc⟩,hu⟩

theorem failure_iff_unit_rows :
    ¬ Original ↔ ∃ (r n : ℕ) (A : Frame n r) (w : Fin n → ℝ),
      3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Extremal A w ∧ ∀ i, sq (A i) = 1 := by
  constructor
  · intro h
    obtain ⟨r,n,A,w,he⟩ := minimum_exists h
    obtain ⟨v,C,_,_,hf,hu⟩ := he.unit_partner
    exact ⟨r,n,A*C,v,he.rank,he.size,he.upper,hf,hu⟩
  rintro ⟨_,_,_,_,_,_,_,he,_⟩
  exact he.failure

end RA18.Weight
