module

public import RankCompetition.TR05.JetExternal

/-!
The rank of one row contains a full local frame and all external radial blocks.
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

abbrev localSize (b : I → ℕ) (S : Finset I) := fun j : S => b j

def localSpace (p : I → K → ℝ[X]) :=
  room H.mask (fun i : S => p i) (localSize b S)

def rowSpace (p : I → K → ℝ[X]) :=
  reserveSpace H b (localSpace H b S p) Sᶜ p

def demand (h : ℕ) (b : I → ℕ) (S : Finset I) :=
  (∑ i ∈ S, b i)*h + S.card + ∑ i ∈ Sᶜ, b i

theorem one_row (hf : FullFrame H (localSize b S))
    (hc : demand (Fintype.card K) b S ≤ Fintype.card Q) :
    ∃ p, demand (Fintype.card K) b S ≤ finrank ℝ (rowSpace H b S p) := by
  obtain ⟨p,hp⟩ := hf
  let A := room H.mask p (localSize b S)
  have he : finrank ℝ A = (∑ i ∈ S, b i)*Fintype.card K + S.card := by
    rw [linearIndependent_iff_card_eq_finrank_span] at hp
    rw [show finrank ℝ A = _ from hp.symm,slots_size,Fintype.card_coe]
    rw [sum_subtype S (fun _ => Iff.rfl) b]
  have hh := extend_list H b A Sᶜ (by rw [he]; exact hc)
  obtain ⟨q,hq⟩ := hh
  let z (i : I) := if h : i ∈ S then p ⟨i,h⟩ else q i
  have hz : localSpace H b S z = A := by
    have h : (fun i : S => z i) = p := funext fun i => by simp [z,i.property]
    rw [localSpace,h]
  have ht : circles H b Sᶜ z = circles H b Sᶜ q := by
    funext j
    simp only [circles,z,dite_eq_right (mem_compl.mp j.1.property)]
  refine ⟨z,?_⟩
  rw [rowSpace,hz,reserveSpace,ht,demand,← he]
  exact hq

end RankCompetition.TR05.Jet
