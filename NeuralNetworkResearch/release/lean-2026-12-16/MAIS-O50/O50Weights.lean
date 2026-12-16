import O50Signs
import O50Freeze

/-! # MAIS-O50: exact event mass and unchanged joint square law -/

open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace O50
noncomputable section
variable {m k : ℕ} {σ : ℝ}

abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Enc (m k : ℕ) := Fin k → Row m
abbrev Dec (m k : ℕ) := Fin m × Fin k → ℝ
abbrev Sample (m k : ℕ) := Enc m k × Dec m k

def rowLaw (m : ℕ) (σ : ℝ) := Measure.pi fun _ : Fin m => gauss σ
def encLaw (m k : ℕ) (σ : ℝ) := Measure.pi fun _ : Fin k => rowLaw m σ
def decLaw (m k : ℕ) (σ : ℝ) := Measure.pi fun _ : Fin m × Fin k => gauss σ
def sampleLaw (m k : ℕ) (σ : ℝ) := (encLaw m k σ).prod (decLaw m k σ)

instance : IsProbabilityMeasure (rowLaw m σ) := by unfold rowLaw; infer_instance
instance : IsProbabilityMeasure (encLaw m k σ) := by unfold encLaw; infer_instance
instance : IsProbabilityMeasure (decLaw m k σ) := by unfold decLaw; infer_instance
instance : IsProbabilityMeasure (sampleLaw m k σ) := by unfold sampleLaw; infer_instance

def start (u : Sample m k) : Param m k :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (fun ji => u.1 ji.1 ji.2) (fun _ => 0))
    (Sum.elim (fun ij => u.2 ij) (fun _ => 0)))

def allPositive (m : ℕ) : Set (Row m) := univ.pi fun _ => Ioi 0
def good (m k : ℕ) : Set (Enc m k) := (univ.pi fun _ => (allPositive m)ᶜ)ᶜ
def negative (m k : ℕ) : Set (Dec m k) := univ.pi fun _ => Iio 0
def event (m k : ℕ) := (good m k) ×ˢ (negative m k)

theorem event_eq (u : Sample m k) : u ∈ event m k ↔ Initial (start u) := by
  change (u.1 ∈ good m k ∧ u.2 ∈ negative m k) ↔ _
  simp [good, negative, allPositive, Initial, Signs, start, W, V, b, c,
    Prod.forall]
  aesop

theorem measurable_event : MeasurableSet (event m k) :=
  (MeasurableSet.univ_pi (fun _ => (MeasurableSet.univ_pi
    (fun _ => measurableSet_Ioi)).compl)).compl.prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Iio)

def sqRow (x : Row m) : Row m := fun i => x i ^ 2
def squares (w : Enc m k) : Enc m k := fun j => sqRow (w j)

@[fun_prop] theorem msqRow : Measurable (sqRow (m:=m)) := by unfold sqRow; fun_prop
@[fun_prop] theorem msquares : Measurable (squares (m:=m) (k:=k)) := by unfold squares; fun_prop

def mass (m k : ℕ) : ℝ≥0∞ :=
  ((2:ℝ≥0∞)⁻¹)^(m*k) * (1 - (1 - ((2:ℝ≥0∞)⁻¹)^m)^k)

theorem enc_factor (hσ : 0 < σ) :
    Factor (encLaw m k σ) (good m k) squares (1 - (1 - ((2:ℝ≥0∞)⁻¹)^m)^k) := by
  have h1 : Factor (rowLaw m σ) (allPositive m) sqRow (((2:ℝ≥0∞)⁻¹)^m) := by
    simpa only [Fintype.card_fin] using (square_factor hσ).iid (by fun_prop) (Fin m)
  have hp : MeasurableSet (allPositive m) := .univ_pi fun _ => measurableSet_Ioi
  have h2 := (h1.compl hp msqRow).iid msqRow (Fin k)
  have h3 := h2.compl (.univ_pi fun _ => hp.compl) msquares
  simpa only [Fintype.card_fin] using h3

theorem dec_mass (hσ : 0 < σ) : decLaw m k σ (negative m k) = ((2:ℝ≥0∞)⁻¹)^(m*k) := by
  rw [decLaw,negative,Measure.pi_pi]
  simp [negative_mass hσ]

theorem joint (hσ : 0 < σ) {B : Set (Enc m k)} (hB : MeasurableSet B) :
    sampleLaw m k σ {u | u ∈ event m k ∧ squares u.1 ∈ B} =
      mass m k * encLaw m k σ (squares ⁻¹' B) := by
  have he : {u : Sample m k | u ∈ event m k ∧ squares u.1 ∈ B} =
      ((squares ⁻¹' B) ∩ good m k) ×ˢ negative m k := by
    ext u
    simp only [mem_setOf_eq, event, mem_prod,mem_inter_iff, mem_preimage]
    tauto
  rw [he,sampleLaw,Measure.prod_prod,dec_mass hσ,(enc_factor hσ).eval msquares hB, mass]
  ring

theorem event_mass (m k : ℕ) (hσ : 0 < σ) :
    sampleLaw m k σ (event m k) = mass m k := by
  simpa using joint (m:=m) (k:=k) hσ MeasurableSet.univ

theorem ae_weights (m k : ℕ) (hσ : 0 < σ) :
    ∀ᵐ u ∂sampleLaw m k σ, ∀ j i, u.1 j i ≠ 0 := by
  have h0 : ∀ᵐ x ∂gauss σ, x ≠ 0 := by rw [ae_iff]; simpa using zero_null hσ
  have hw : ∀ᵐ w ∂encLaw m k σ, ∀ j i, w j i ≠ 0 :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin k => rowLaw m σ) (i:=j)).eventually
        ((Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin m => gauss σ) (i:=i)).eventually h0)
  exact Measure.quasiMeasurePreserving_fst.ae hw

end
end O50

#print axioms O50.joint
#print axioms O50.event_mass
