import FirstPoleHeight

/-! At a single original prime the number of geometric sheets is its
ramification index times its residue degree. This also supplies an
embedding over the chosen series field whenever the weight is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyOne familyOne_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyOne familyOne_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyOne familyOne_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyOne familyOne_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

open scoped Classical
local notation "C₁" => FirstOriginalIntegral
local instance : IsDedekindDomain C₁ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₁
local instance : IsFractionRing C₁ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


variable {Ω Γ : Type} [Field Ω] [Algebra PencilField Ω]
    [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ}

def supports (v : Valuation Ω Γ) (q : FirstPlaces) (σ : FirstEmb Ω) : Prop :=
  ∀ x : PencilSource, v (σ x) ≤ 1 ↔ regular q.val x

theorem supports.small {q : FirstPlaces} {σ : FirstEmb Ω} (h : supports ν q σ)
    (x : PencilSource) : ν (σ x) < 1 ↔ originalVal q x < 1 :=
  (small_iff PencilField PencilSource Ω ν (zeroPrime (L 31)) σ q h x).trans
    (original_small q x).symm

theorem supports.unique {p q : FirstPlaces} {σ : FirstEmb Ω}
    (hp : supports ν p σ) (hq : supports ν q σ) : p=q := by
  apply Subtype.ext
  ext a
  have ps : originalVal p a.val < 1 ↔ a ∈ p.val :=
    (actualFirstHeightOne p).valuation_lt_one_iff_mem a
  have qs : originalVal q a.val < 1 ↔ a ∈ q.val :=
    (actualFirstHeightOne q).valuation_lt_one_iff_mem a
  exact ps.symm.trans (((hp.small a.val).symm.trans (hq.small a.val)).trans qs)

def weightOf (q : FirstPlaces) : ℕ :=
  let p : Ideal C₁ := q.val
  Ideal.ramificationIdx (S:=C₁) p PencilBase * Ideal.inertiaDeg (S:=C₁) p PencilBase

variable [IsAlgClosed Ω]

theorem local_sheet_count (hc : CenteredAtZero ν) (i : Fintype FirstPlaces)
    (q : FirstPlaces) : Nat.card {σ : FirstEmb Ω // supports ν q σ} = weightOf q := by
  refine (first_count_by_place hc (supports ν q) (fun p => p=q) i ?_).trans ?_
  · dsimp only
    intro σ p h
    exact ⟨fun hq => supports.unique h hq,fun e => e ▸ h⟩
  · let := i
    unfold firstWeight
    dsimp only
    rw [Finset.sum_filter, Finset.sum_eq_single q]
    · rw [ite_eq_left rfl]
      rfl
    · intro p _ h
      exact ite_eq_right h
    · simp

theorem sheet_at (hc : CenteredAtZero ν) (i : Fintype FirstPlaces)
    (q : FirstPlaces) (h : weightOf q ≠ 0) : ∃ σ, supports ν q σ := by
  by_contra! he
  let : IsEmpty {σ : FirstEmb Ω // supports ν q σ} :=
    ⟨fun s => he s.val s.property⟩
  apply h
  rw [←local_sheet_count hc i q]
  simp

#print axioms supports.small
#print axioms supports.unique
#print axioms local_sheet_count
#print axioms sheet_at
end
end MultiplicationBudget.BReflection.GeometricMass
