module

public import StructureCompetition.Physical45.ReadArms

/-! Each simple real position adds one actual product, followed by a bounded readout. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}
variable {d : D → Thirteen} {z : D → Marks45.Chart} {v : D → ℝ}

theorem append_arm [CompactSpace D] (hs : Stage S)
    (h : PrefixRead b S t τ (fun x => (z x).1))
    (hτ : Continuous τ) (hz : Continuous z) (hv : Continuous v)
    (guard : ∀ x, armGuard (z x) (v x)) :
    ∃ R : D → ℝ[X], Stage (extend S b R) ∧
      Wire b (extend S b R) (fun x => V t (C (τ x)*X) (z x) (v x)) := by
  let d := fun x => interpolate (z x) (v x)
  have hd : Continuous d := by
    unfold d interpolate
    fun_prop
  have hn := h.Nwire hτ hd
  have hm := h.Mwire hτ hd
  obtain ⟨hl,hr⟩ := real_split hv ((continuous_apply 0).comp hd) hn hm
  refine ⟨_,hs.push hl hr,((fresh _ _ _).add ((h.oldWire hτ hd).old _)).congr ?_⟩
  intro x
  exact congrArg (fun p => p+readout t (C (τ x)*X) (z x).1 (d x))
    (arm_split (le_of_lt (guard x)) _ _)

theorem interpolate_arms {u : D → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hz : Continuous z) (hn : ∀ x, u x ≠ v x)
    (hu' : ∀ x, root (z x) (u x)) (hv' : ∀ x, root (z x) (v x))
    (hf : Wire b S (fun x => V t (C (τ x)*X) (z x) (u x)))
    (hg : Wire b S (fun x => V t (C (τ x)*X) (z x) (v x))) :
    Wire b S (fun x => F t (C (τ x)*X) (z x)) ∧
      Wire b S (fun x => G t (C (τ x)*X) (z x)) := by
  have inv : Continuous (fun x => (v x-u x)⁻¹) :=
    (hv.sub hu).inv₀ (fun x => sub_ne_zero.mpr (hn x).symm)
  have c : Continuous (fun x => (z x).1 8) := by fun_prop
  have sl := (hg.sub hf).scale inv
  have it := hf.sub (sl.scale hu)
  exact ⟨(sl.sub (it.scale c)).congr fun x => (physical_recovery t _ (hn x) (hu' x) (hv' x)).1,
    it.congr fun x => (physical_recovery t _ (hn x) (hu' x) (hv' x)).2⟩

end
end StructureCompetition.Physical45.Weights
