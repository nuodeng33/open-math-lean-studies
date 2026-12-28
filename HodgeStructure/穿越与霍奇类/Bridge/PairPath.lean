import PairChoices
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.InnerProductSpace.PiL2

open StructureCompetition Set Filter Topology Module
open scoped InnerProductSpace
noncomputable section
namespace PairExtension

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]


/-- Vary the frame in a complex pencil, avoiding at most finitely many bad scalars. -/
def penc (T : Op H) (z : ℂ) : Op H := 1 - z • (1 - T)
def reg (T : Op H) := {z : ℂ | IsUnit (penc T z)}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem penc_zero (T : Op H) : penc T 0 = 1 := by simp [penc]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem penc_one (T : Op H) : penc T 1 = T := by simp [penc]

theorem reg_conn (T : Op H) : IsConnected (reg T) := by
  have bad : (reg T)ᶜ ⊆ (fun z : ℂ => z⁻¹) '' spectrum ℂ (1 - T.toLinearMap) := by
    intro z hz
    refine ⟨z⁻¹, ?_, inv_inv _⟩
    by_contra h
    apply hz
    change IsUnit (penc T z)
    by_cases hz' : z = 0
    · rw [hz',penc_zero]; exact isUnit_one
    have hu := spectrum.notMem_iff.mp h
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
    have hv : (penc T z).toLinearMap =
        algebraMap ℂ (Module.End ℂ H) z *
          (algebraMap ℂ (Module.End ℂ H) z⁻¹ - (1 - T.toLinearMap)) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hz', map_one, ← Algebra.smul_def]
      rfl
    rw [hv]
    exact ((isUnit_iff_ne_zero.mpr hz').map _).mul hu
  have hc : (reg T)ᶜ.Countable :=
    ((Module.End.finite_spectrum (1 - T.toLinearMap)).image _).countable.mono bad
  rw [← compl_compl (reg T)]
  apply hc.isConnected_compl_of_one_lt_rank
  rw [← finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

omit [CompleteSpace H] in
theorem proj_pair (V : Submodule ℂ H) (a : V) (b : Vᗮ) :
    V.starProjection ((a : H) + (b : H)) = a := by
  refine Submodule.eq_starProjection_of_mem_orthogonal a.property ?_
  rw [add_sub_cancel_left]
  exact b.property

theorem change_frame {V W : Submodule ℂ H} (h : finrank ℂ V = finrank ℂ W) :
    ∃ T : Op H, IsUnit T ∧ T * V.starProjection = W.starProjection * T := by
  have e : finrank ℂ Vᗮ = finrank ℂ Wᗮ := by
    have t := V.finrank_add_finrank_orthogonal
    have s := W.finrank_add_finrank_orthogonal
    omega
  let f := LinearEquiv.ofFinrankEq V W h
  let g := LinearEquiv.ofFinrankEq Vᗮ Wᗮ e
  let a := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let b := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let F := a.symm.trans ((f.prodCongr g).trans b)
  let T : Op H := LinearMap.toContinuousLinearMap F.toLinearMap
  have hf (x : V × Vᗮ) : T (a x) = b (f x.1, g x.2) := by
    change F (a x) = _
    simp [F]
  refine ⟨T, ContinuousLinearMap.isUnit_iff_bijective.mpr F.bijective, ?_⟩
  ext x
  obtain ⟨⟨v,w⟩,rfl⟩ := a.surjective x
  change T (V.starProjection (a (v,w))) = W.starProjection (T (a (v,w)))
  rw [hf]
  change T (V.starProjection ((v : H) + (w : H))) =
    W.starProjection (((f v) : H) + ((g w) : H))
  rw [proj_pair, proj_pair]
  have h0 := hf (v,0)
  change T ((v : H) + ((0 : Vᗮ) : H)) = (f v : H) + (g 0 : H) at h0
  simpa using h0

theorem gram_unit (P Q : Op H) (h : P + Q = 1) : IsUnit (gram (P,Q)) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hh : star P (P x) + Q (star Q x) = 0 := hx
  have hz := congrArg (fun u => RCLike.re ⟪u,x⟫_ℂ) hh
  change RCLike.re ⟪star P (P x) + Q (star Q x),x⟫_ℂ = RCLike.re ⟪0,x⟫_ℂ at hz
  rw [inner_add_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.adjoint_inner_right Q, map_add, ← norm_sq_eq_re_inner,
    ← norm_sq_eq_re_inner, inner_zero_left, map_zero] at hz
  have hp : P x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(ContinuousLinearMap.adjoint Q) x‖])
  have hq : (ContinuousLinearMap.adjoint Q) x = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P x‖])
  have he : P x + Q x = x := DFunLike.congr_fun h x
  rw [hp,zero_add] at he
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact calc
    ⟪x,x⟫_ℂ = ⟪Q x,x⟫_ℂ := by rw [he]
    _ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_right Q, hq,inner_zero_right]

def twist (V : Submodule ℂ H) (T : Op H) : Op H :=
  T * V.starProjection * Ring.inverse T

omit [CompleteSpace H] in
theorem twist_idem (V : Submodule ℂ H) {T : Op H} (ht : IsUnit T) :
    twist V T * twist V T = twist V T := by
  unfold twist
  simp only [mul_assoc, ← mul_assoc (Ring.inverse T) T, Ring.inverse_mul_cancel T ht,
    one_mul, ← mul_assoc V.starProjection V.starProjection, sq_proj]

def move (V : Submodule ℂ H) (T : Op H) : Pair H := (1 - twist V T, twist V T)


theorem move_unit (V : Submodule ℂ H) (T : Op H) : IsUnit (gram (move V T)) :=
  gram_unit _ _ (sub_add_cancel _ _)

def walk (V : Submodule ℂ H) (T : Op H) (z : reg T) : Data H :=
  ⟨(move V (penc T z), liftM (move V (penc T z))),
    lift_valid (by
      change (1 - twist V (penc T z)) * twist V (penc T z) = 0
      rw [sub_mul,one_mul,twist_idem V z.property, sub_self]) (move_unit _ _)⟩

theorem walk_cont (V : Submodule ℂ H) (T : Op H) : Continuous (walk V T) := by
  have hp : Continuous (fun z : reg T => penc T z) :=
    continuous_const.sub (continuous_subtypeVal.smul continuous_const)
  have hi : Continuous (fun z : reg T => Ring.inverse (penc T z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hu : IsUnit (penc T z) := z.property
    have hu' : ContinuousAt Ring.inverse (penc T z) := NormedRing.inverse_continuousAt hu.unit
    exact hu'.comp (f := fun z : reg T => penc T z) (hp.continuousAt (x := z))
  have hj : Continuous (fun z : reg T => twist V (penc T z)) :=
    (hp.mul continuous_const).mul hi
  have hm : Continuous (fun z : reg T => move V (penc T z)) :=
    (continuous_const.sub hj).prodMk hj
  have hq : Continuous (fun z : reg T => liftM (move V (penc T z))) :=
    continuous_iff_continuousAt.mpr fun z =>
      (lift_cont (move_unit V (penc T z))).comp (f := fun z : reg T => move V (penc T z))
        (hm.continuousAt (x := z))
  exact (hm.prodMk hq).subtype_mk _

theorem end_walk (V W : Submodule ℂ H) (T : Op H) (z : reg T)
    (h : penc T z * V.starProjection = W.starProjection * penc T z) :
    walk V T z = picked W := by
  have hu : IsUnit (penc T z) := z.property
  have eq : twist V (penc T z) = W.starProjection := by
    rw [twist,h,mul_assoc,Ring.mul_inverse_cancel _ hu, mul_one]
  have e : move V (penc T z) = output (picked W) := by rw [move,eq]; rfl
  have hg : IsUnit (gram (output (picked W))) := e ▸ move_unit V (penc T z)
  apply Subtype.ext
  change (move V (penc T z), liftM (move V (penc T z))) = _
  rw [e, lift_recovers hg]
  rfl

theorem same_walk {V W : Submodule ℂ H} (h : finrank ℂ V = finrank ℂ W) :
    ∃ A : Set (Data H), IsConnected A ∧ A ⊆ robustLocus output ∧
      picked V ∈ A ∧ picked W ∈ A := by
  obtain ⟨T,hu,he⟩ := change_frame h
  let : ConnectedSpace (reg T) := isConnected_iff_connectedSpace.mp (reg_conn T)
  have h₀ : (0 : ℂ) ∈ reg T := by
    change IsUnit (penc T 0)
    rw [penc_zero]
    exact isUnit_one
  have h₁ : (1 : ℂ) ∈ reg T := by
    change IsUnit (penc T 1)
    rwa [penc_one]
  refine ⟨Set.range (walk V T), isConnected_range (walk_cont _ _), ?_,
    ⟨⟨0,h₀⟩,end_walk _ _ _ _ ?_⟩,⟨⟨1,h₁⟩,end_walk _ _ _ _ ?_⟩⟩
  · rintro _ ⟨z,rfl⟩
    exact robust_good (move_unit _ _)
  · change penc T 0 * _ = _ * penc T 0
    rw [penc_zero, one_mul, mul_one]
  · change penc T 1 * _ = _ * penc T 1
    rwa [penc_one]

def allTests (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] := Set.range (sample (H := H))

omit [CompleteSpace H] in
theorem test_nonempty (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : (allTests H).Nonempty :=
  Set.range_nonempty _

theorem compact_all (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] : IsCompact (allTests H) := by
  let : ProperSpace (Op H) := FiniteDimensional.proper ℂ _
  let A := {Q : Op H | Q * Q = Q ∧ star Q = Q}
  have hc : IsClosed A :=
    (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
      (isClosed_eq continuous_id.star continuous_id)
  have hP (Q : Op H) (h : Q ∈ A) :
      Q = (LinearMap.range Q.toLinearMap).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp
      ((isStarProjection_iff Q).mpr ⟨h.1,h.2⟩)).choose_spec
  have hk : IsCompact A := by
    apply (isCompact_closedBall (0 : Op H) 1).of_isClosed_subset hc
    intro Q h
    rw [Metric.mem_closedBall, dist_zero_right, hP Q h]
    exact Submodule.starProjection_norm_le _
  have he : allTests H = (fun Q : Op H => (1-Q,Q)) '' A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨V,rfl⟩
      exact ⟨V.starProjection,⟨sq_proj V,(isSelfAdjoint_starProjection V).star_eq⟩,rfl⟩
    · rintro _ ⟨Q,hQ,rfl⟩
      refine ⟨LinearMap.range Q.toLinearMap,?_⟩
      simp only [sample, ← hP Q hQ]
  rw [he]
  exact hk.image ((continuous_const.sub continuous_id).prodMk continuous_id)

end PairExtension
