import RestoredFoldDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank in the unnormalized coefficient space for both signs, all
three budgets, arbitrary translations and both signs of the dilation. -/
namespace StructureCompetition.IsolatedGaps.BasicChart
open Polynomial Filter Topology
open StructureCompetition.PencilSelection (translated_row)
open scoped Polynomial
noncomputable section

open Module

variable {l : Level}

theorem restore_dimension (l : Level) :
    finrank ℝ (RawInput l) = finrank ℝ (VectorAt l.degree) := by
  have := l.degree_pos
  simp only [RawInput,VectorAt,Space,finrank_prod,finrank_self,
    finrank_pi,Fintype.card_fin]
  omega

theorem restore_bijective (x : RawInput l) (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) :
    Function.Bijective (fderiv ℝ (packRaw l) x) := by
  have hm : make (packRaw l x) = restore l x := make_inv (by rw [read_degree x ha hs]; omega)
  have ht : (make (packRaw l x)).coeff l.degree ≠ 0 := by rw [hm,restore_top x hs]; exact ha
  have hb : betaRow l.degree (make (packRaw l x)) ≠ 0 := by
    rw [hm,← cube_root3 (betaRow l.degree (restore l x)),restore_root x ha hs]
    exact pow_ne_zero _ (inv_ne_zero hs)
  have he : unpackRaw l ∘ packRaw l =ᶠ[𝓝 x] id := by
    have hu : ContinuousAt (fun y : RawInput l => y.2.2.1) x := by fun_prop
    filter_upwards [continuousAt_fst.eventually_ne ha,hu.eventually_ne hs] with y hy hy'
    exact unpack_pack y hy hy'
  have hd := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (unpack_diff _ ht hb) (pack_diff _ hs),fderiv_id] at hd
  have hinj : Function.Injective (fderiv ℝ (packRaw l) x) := by
    intro u v huv
    have e := congrArg (fderiv ℝ (unpackRaw l) (packRaw l x)) huv
    change ((fderiv ℝ (unpackRaw l) (packRaw l x)).comp (fderiv ℝ (packRaw l) x)) u =
      ((fderiv ℝ (unpackRaw l) (packRaw l x)).comp (fderiv ℝ (packRaw l) x)) v at e
    rw [hd] at e
    exact e
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ (packRaw l) x).toLinearMap) (restore_dimension l)).mp hinj⟩

def onFold (l : Level) (σ : Side) (c : ℝ) (x : RawInput l) : RawInput l :=
  (x.1,x.2.1,x.2.2.1,program l σ c x.2.2.2)

def fullOutput (l : Level) (σ : Side) (c : ℝ) := packRaw l ∘ onFold l σ c

variable (σ : Side) (c : ℝ) (x : RawInput l)

theorem onFold_diff : DifferentiableAt ℝ (onFold l σ c) x := by
  have h := (program_smooth l σ c).differentiable one_ne_zero
  unfold onFold
  fun_prop

theorem onFold_onto (hx : x.2.2.2.1 ≠ 0) :
    Function.Surjective (fderiv ℝ (onFold l σ c) x) := by
  let g (y : RawInput l) : RawInput l :=
    (y.1,y.2.1,y.2.2.1,localChoice l σ c x.2.2.2.1 y.2.2.2)
  have eg : g (onFold l σ c x) = x := by
    simp only [g,onFold,choice_at]
  have hp : DifferentiableAt ℝ (fun y : RawInput l => y.2.2.2) (onFold l σ c x) := by fun_prop
  have hs := (choice_smooth l σ c x.2.2.2 hx).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ g (onFold l σ c x) := by
    exact differentiableAt_fst.prodMk (differentiableAt_snd.fst.prodMk
      (differentiableAt_snd.snd.fst.prodMk (hs.comp (onFold l σ c x) (f:=fun y : RawInput l => y.2.2.2) hp)))
  have he : onFold l σ c ∘ g =ᶠ[𝓝 (onFold l σ c x)] id := by
    filter_upwards [hp.continuousAt.eventually (choice_right l σ c x.2.2.2 hx)] with y hy
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hy))
  have h := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (onFold_diff σ c _) hg,eg,fderiv_id] at h
  intro v
  exact ⟨fderiv ℝ g (onFold l σ c x) v,DFunLike.congr_fun h v⟩

theorem regular_restored (ha : x.1 ≠ 0) (hs : x.2.2.1 ≠ 0) (hx : x.2.2.2.1 ≠ 0) :
    Function.Bijective (fderiv ℝ (fullOutput l σ c) x) := by
  have ho : Function.Surjective (fderiv ℝ (fullOutput l σ c) x) := by
    rw [fullOutput,fderiv_comp _ (pack_diff (onFold l σ c x) hs) (onFold_diff σ c x)]
    exact (restore_bijective (onFold l σ c x) ha hs).2.comp (onFold_onto σ c x hx)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ (fullOutput l σ c) x).toLinearMap) (restore_dimension l)).mpr ho,ho⟩

theorem original_readout {b : ℝ[X]} (hb : Bare l b) {s : ℝ} (hs : s ≠ 0)
    {y : Space l} (hy : encode l 1 y ∈ family l σ c b s)
    {a u : ℝ} (ha : a ≠ 0) (hu : u ≠ 0) (t : ℝ) :
    ∃ z : Space l, z.1 = s ∧ bare l z = b ∧
      fullOutput l σ c (a,t,u,z) =
        coordinates (l.degree+1) (C a * taylor t (dilate l.degree u (encode l 1 y))) ∧
      Function.Bijective (fderiv ℝ (fullOutput l σ c) (a,t,u,z)) := by
  obtain ⟨z,rfl,rfl,rfl⟩ := (parameter_exact l σ c y s hb).mp hy
  exact ⟨z,rfl,rfl,rfl,regular_restored σ c (a,t,u,z) ha hu hs⟩

#print axioms regular_restored
#print axioms original_readout
end
end StructureCompetition.IsolatedGaps.BasicChart
