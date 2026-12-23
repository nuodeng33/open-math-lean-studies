module

public import StructureCompetition.BinaryForms.RadialLift

/-! The circle solution of the ratio equation along an open critical arc is simple at every point. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {x y t a : ℝ} {A : ℕ → ℂ} {φ : ℝ → ℝ}

def angularRatio (φ : ℝ → ℝ) (t : ℝ) := cis t/cis (φ t)

theorem cis_ratio (φ : ℝ → ℝ) (t : ℝ) : cis (φ t)*angularRatio φ t=cis t :=
  mul_div_cancel₀ _ (cis_ne _)

theorem continuous_cis : Continuous cis :=
  continuous_iff_continuousAt.mpr (fun t => (deriv_cis t).continuousAt)

theorem continuous_angular (hφ : Continuous φ) : Continuous (angularRatio φ) :=
  continuous_cis.div (continuous_cis.comp hφ) (fun _ => cis_ne _)

structure ArcMatch (d : ℕ) (P : ℝ[X]) (x y a : ℝ) (φ : ℝ → ℝ) : Prop
    extends Parametrizes x y a (step d) φ where
  arc : FullArc d P x y
  values : ∀ t∈Ioo x y, traceForm d P t=cos (d*φ t)

theorem FullArc.matching (h : FullArc d P x y) (hd : 0<d) : ∃ a φ, ArcMatch d P x y a φ := by
  obtain ⟨a,φ,hφ,hv⟩ := h.matching_cosine hd
  exact ⟨a,φ,hφ,h,hv⟩

theorem ArcMatch.equation (h : ArcMatch d P x y a φ) (ha : FourierData d P A)
    (ht : t∈Ioo x y) :
    ratioEquation d (diskPolynomial d A) (cis (φ t)) (angularRatio φ t)=0 := by
  rw [ratio_iff (t := angularRatio φ t) (cis_ne _) (div_ne_zero (cis_ne _) (cis_ne _)),cis_ratio,
    ha.laurent_trace,slit_trace,h.values _ ht]

theorem ArcMatch.regular (h : ArcMatch d P x y a φ) (ha : FourierData d P A)
    (ht : t∈Ioo x y) :
    (diskCritical d (diskPolynomial d A)).eval (cis (φ t)*angularRatio φ t)≠0 := by
  rw [cis_ratio,Ne,ha.disk_critical_zero]
  exact h.arc.regular _ ht

theorem ArcMatch.local_solves (h : ArcMatch d P x y a φ) (ha : FourierData d P A)
    (hd : 0<d) (ht : t∈Ioo x y) :
    ∃ B, LocalRatio d (diskPolynomial d A) (cis (φ t)) (angularRatio φ t) B ∧
      ∀ᶠ u in 𝓝 t, inverseTrace B (cis (φ u))=cis u := by
  obtain ⟨B,hb⟩ := local_ratio hd (h.equation ha ht) (h.regular ha ht)
  have he := hb.matches ((continuous_cis.comp h.cont).tendsto t)
    ((continuous_angular h.cont).tendsto t)
    ((isOpen_Ioo.eventually_mem ht).mono (fun u hu => h.equation ha hu))
  refine ⟨B,hb,?_⟩
  filter_upwards [he] with u hu
  rw [inverseTrace,show B (cis (φ u))=angularRatio φ u from hu,cis_ratio]

end
end StructureCompetition.BinaryForms
