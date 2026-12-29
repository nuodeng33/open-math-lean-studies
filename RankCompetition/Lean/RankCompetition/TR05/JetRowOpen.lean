module

public import RankCompetition.TR05.JetRowMatrix

/-!
The rank obtained separately in each row holds for one common family of paths.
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

theorem row_poly : ∀ v, PMap (fun x => rowLinear H b S (unpack b x) v) := by
  have he (i : I) (s : Finset K) (j : ℕ) :
      IsPoly (fun x : Data b K => (item s (x i)).coeff j) :=
    (item_family (b:=b) i s).polynomial PMap.id (fun _ => lcoeff ℝ j)
      (fun _ => IsPoly.const _)
  have hi (z : Slots (localSize b S) K) :
      PMap (fun x => beams H.mask (fun i : S => unpack b x i) z) := by
    apply poly_pi
    intro q
    obtain ⟨i,_|⟨k,j⟩⟩ := z
    · exact he i _ 0
    simp only [beams,term,anglePoly]
    by_cases h : k ∈ H.mask q
    · simp only [ite_eq_left h]
      exact he i _ j.val
    simp only [ite_eq_right h]
    exact IsPoly.const _
  have hc (z : Σ i : ↥(Sᶜ), Fin (b i)) :
      PMap (fun x => circles H b Sᶜ (unpack b x) z) :=
    poly_pi fun q => he z.1 _ z.2.val
  rintro ⟨u,w⟩
  simp only [rowLinear,LinearMap.coprod_apply,Fintype.linearCombination_apply]
  exact (PMap.sum _ (z:=fun i x => u i • beams H.mask (fun j : S => unpack b x j) i)
    (fun _ _ => PMap.smul (.const _) (hi _))).add
      (PMap.sum _ (z:=fun i x => w i • circles H b Sᶜ (unpack b x) i)
        (fun _ _ => PMap.smul (.const _) (hc _)))

theorem general_row (hb : ∀ i, 0 < b i) (hf : FullFrame H (localSize b S))
    (hc : demand (Fintype.card K) b S ≤ Fintype.card Q) :
    General (fun x : Data b K =>
      demand (Fintype.card K) b S ≤ finrank ℝ (rowSpace H b S (unpack b x))) := by
  obtain ⟨p,hp⟩ := one_row H b S hf hc
  let z : Data b K := fun i => readPoly (b i) (p i)
  apply (Growth.lower (fun x => rowLinear H b S (unpack b x)) (row_poly H b S) z).mono
  intro x hx
  dsimp only [z] at hx
  rw [row_range,row_range,row_cut H b S p hb] at hx
  exact hp.trans hx

end RankCompetition.TR05.Jet
