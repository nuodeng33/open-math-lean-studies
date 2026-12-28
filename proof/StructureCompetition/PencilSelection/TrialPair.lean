module

public import StructureCompetition.PencilSelection.RawPencil

/-!
# Admissible trials and the ordinary chart

PAIR-OBSTRUCTION.md §5. Off the incidence, the rank and degree
conditions may be tested separately. On a simultaneous pair the
row drop is forced, with no rows discarded from either operand.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Pivotal (f g : ℝ[X]) : Prop := f.coeff 24 ≠ 0 ∧ (eraseHead f g).coeff 20 ≠ 0

def InRows (f g : ℝ[X]) : Prop :=
  f.natDegree ≤ 24 ∧ (eraseHead f g).natDegree ≤ 20

def Usable (f g : ℝ[X]) : Prop :=
  Pivotal f g ∧ (InRows f g → PairGuards (trialFirst f) (trialSecond f g))

def OrdinaryOutput (p : ℝ[X]) : Prop :=
  ∃ (f g z : ℝ[X]) (a t : ℝ), StandardPair f g ∧ f.coeff 23 = 0 ∧ OrdinaryPair f g ∧
    z ∈ recoveredSpace f g ∧ a ≠ 0 ∧ p = taylor t (C a*(f*g)+z)

def ordinaryImage : Set Ambient :=
  {x | ∃ p, OrdinaryOutput p ∧ coefficients p = x}

def allSevenImage : Set Ambient :=
  {x | ∃ p, p.natDegree = 44 ∧ (∃ V, Program initial 7 V ∧ p ∈ V) ∧ coefficients p = x}

variable {f g z : ℝ[X]}

theorem Pivotal.minor (h : Pivotal f g) : headMinor f g ≠ 0 := by
  intro he
  exact h.2 ((eraseHead_coefficient h.1 g).2.trans (by rw [he,zero_div]))

theorem Pivotal.standard (h : Pivotal f g) (hd : InRows f g) :
    StandardPair (monicAt 24 f) (monicAt 20 (eraseHead f g)) := by
  obtain ⟨h₁,h₂⟩ := monicAt_degree h.1 hd.1
  obtain ⟨h₃,h₄⟩ := monicAt_degree h.2 hd.2
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Pivotal.centered (h : Pivotal f g) (hd : InRows f g) :
    StandardPair (trialFirst f) (trialSecond f g) ∧ (trialFirst f).coeff 23 = 0 :=
  ⟨(h.standard hd).translate _,(h.standard hd).centered⟩

theorem RawPencil.usable (Q : RawPencil) : Usable Q.f Q.g := by
  refine ⟨Q.pivots,fun _ => ?_⟩
  rw [Q.normalized.1,Q.normalized.2]
  exact Q.guards

theorem Joint24.trial (h : Joint24 f g) (hp : Pivotal f g) :
    InRows f g ∧ Joint24 (trialFirst f) (trialSecond f g) := by
  obtain ⟨df,dg,V,hV,hf,hg⟩ := h
  obtain ⟨hd,hs,h₁,h₂⟩ := reduced_pair hV hf hg hp.minor df dg hp.1
  have hj : Joint24 (monicAt 24 f) (monicAt 20 (eraseHead f g)) :=
    ⟨hs.deg1.le,hs.deg2.trans_le (by decide),V,hV,h₁,h₂⟩
  exact ⟨⟨df,hd.le⟩,hj.translate _⟩

theorem Pivotal.product (h : Pivotal f g) :
    taylor (-(trialShift f)) (C (f.coeff 24*(eraseHead f g).coeff 20) *
      (trialFirst f * trialSecond f g)) = trialProduct f g := by
  rw [taylor_mul,taylor_C,taylor_mul,trialFirst,trialSecond,taylor_taylor,taylor_taylor,
    neg_add_cancel,taylor_zero,taylor_zero,monicAt,monicAt,map_mul,trialProduct]
  have h₁ := congrArg (C : ℝ →+* ℝ[X]) (mul_inv_cancel₀ h.1)
  have h₂ := congrArg (C : ℝ →+* ℝ[X]) (mul_inv_cancel₀ h.2)
  rw [map_mul,map_one] at h₁ h₂
  calc
    _ = (C (f.coeff 24)*C (f.coeff 24)⁻¹) *
        (C ((eraseHead f g).coeff 20)*C ((eraseHead f g).coeff 20)⁻¹) * (f*eraseHead f g) := by ring
    _ = _ := by rw [h₁,h₂,one_mul,one_mul]

theorem Joint24.ordinary_output (h : Joint24 f g) (hu : Usable f g) (z : ℝ[X]) :
    OrdinaryOutput (trialProduct f g + trialRetraction f g z) := by
  obtain ⟨hd,hj⟩ := h.trial hu.1
  obtain ⟨hs,hc⟩ := hu.1.centered hd
  have ho := (hu.2 hd).ordinary hs hc hj
  refine ⟨trialFirst f,trialSecond f g,prefixRetraction _ _ (taylor (trialShift f) z),
    _, -(trialShift f),hs,hc,ho,retraction_mem _ _ _,mul_ne_zero hu.1.1 hu.1.2,?_⟩
  rw [map_add,hu.1.product]
  rfl

end
end StructureCompetition.PencilSelection
