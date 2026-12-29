module

public import RankCompetition.TR05.JetRow

/-!
Only the coefficients below the block length affect the row rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
  (H : Chart K Q) (b : I → ℕ) (S : Finset I)

def unpack (x : Data b K) (i : I) := input (x i)

def rowLinear (p : I → K → ℝ[X]) :=
  (Fintype.linearCombination ℝ
    (beams (b:=localSize b S) H.mask (fun i : S => p i))).coprod
      (Fintype.linearCombination ℝ (circles H b Sᶜ p))

omit [Fintype Q] in
theorem row_range (p : I → K → ℝ[X]) :
    (rowLinear H b S p).range = rowSpace H b S p := by
  rw [rowLinear,LinearMap.range_coprod,Fintype.range_linearCombination,
    Fintype.range_linearCombination]
  rfl

omit [Fintype K] [Fintype Q] in
theorem row_cut (p : I → K → ℝ[X]) (hb : ∀ i, 0 < b i) :
    rowSpace H b S (unpack b (fun i => readPoly (b i) (p i))) = rowSpace H b S p := by
  let f i := input (readPoly (b i) (p i))
  have he (i : I) (s : Finset K) (j : ℕ) (hj : j < b i) :
      (∏ k ∈ s, f i k).coeff j = (∏ k ∈ s, p i k).coeff j := by
    have h := X_pow_dvd_iff.mp (cut (b i) s (p i)) j hj
    rwa [coeff_sub,sub_eq_zero] at h
  have hi : beams (b:=localSize b S) H.mask (fun i : S => f i) =
      beams H.mask (fun i : S => p i) := by
    funext z q
    obtain ⟨i,_|⟨k,j⟩⟩ := z
    · exact he i _ 0 (hb i)
    change (anglePoly H.mask (f i) k q).coeff j = (anglePoly H.mask (p i) k q).coeff j
    unfold anglePoly
    split
    · exact he i _ _ j.isLt
    rfl
  have hc : circles H b Sᶜ f = circles H b Sᶜ p := by
    funext z q;exact he z.1 _ _ z.2.isLt
  change rowSpace H b S f = _
  simp only [rowSpace,reserveSpace,localSpace,room,hi,hc]

end RankCompetition.TR05.Jet
