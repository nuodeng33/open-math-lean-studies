module

public import RankCompetition.TR05.JetListMap

/-!
Every witnessed joint coefficient rank holds on a polynomial open set of finite path parameters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [DecidableEq K] (H : Chart K Q)
    (q l b : I → ℕ)

theorem readColumn_cut (p : I → K → ℝ[X])
    (hq : ∀ i, q i ≤ b i) (hl : ∀ i, l i ≤ b i) :
    readColumn H q l (unpack b (fun i => readPoly (b i) (p i))) = readColumn H q l p := by
  let f i := input (readPoly (b i) (p i))
  have he (i : I) (s : Finset K) (j : ℕ) (hj : j < b i) :
      (∏ k ∈ s, f i k).coeff j = (∏ k ∈ s, p i k).coeff j := by
    have h := X_pow_dvd_iff.mp (cut (b i) s (p i)) j hj
    rwa [coeff_sub,sub_eq_zero] at h
  funext z x
  obtain ⟨i,⟨_|k,j⟩⟩ := z
  · exact he i _ j.val (j.isLt.trans_le (hl i))
  change (anglePoly H.mask (f i) k x).coeff j.val =
    (anglePoly H.mask (p i) k x).coeff j.val
  unfold anglePoly
  split
  · exact he i _ j.val (j.isLt.trans_le (hq i))
  rfl

theorem generic_pool [Fintype K] [Fintype Q] [Fintype I]
    (hq : ∀ i, q i ≤ b i) (hl : ∀ i, l i ≤ b i)
    {d : ℕ} (p : I → K → ℝ[X]) (hp : d ≤ finrank ℝ (pool H q l p)) :
    General (fun x => d ≤ finrank ℝ (pool H q l (unpack b x))) := by
  let z : Data b K := fun i => readPoly (b i) (p i)
  apply (Growth.lower (fun x => listMap H q l (unpack b x))
    (listMap_poly H q l b) z).mono
  intro x hx
  have he : listMap H q l (unpack b z) = listMap H q l p :=
    congrArg (Fintype.linearCombination ℝ) (readColumn_cut H q l b p hq hl)
  rw [he,listMap_range,listMap_range] at hx
  exact hp.trans hx

end RankCompetition.TR05.Jet
