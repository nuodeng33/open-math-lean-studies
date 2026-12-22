module

public import StructureCompetition.MomentComparison.Defect

/-! Conic reduction preserving the image, the weighted defect and the cost. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Family (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :=
  Set ((Sym E →ₗ[ℝ] Sym F) × ℝ)

abbrev Triple (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :=
  Sym F × ℝ × ℝ

def generator (A : Family E F) (z : (↥A) × ↥(sphere (0 : E) 1)) : Triple F :=
  (z.1.val.1 (atom z.2.val),z.1.val.2,mass z.1.val.1)

def dataCone (A : Family E F) := Conic (generator A)

def Realizes (A : Family E F) (Y : Triple F) (n : ℕ) :=
  ∃ (Φ : Fin n → Sym E →ₗ[ℝ] Sym F) (b w : Fin n → ℝ) (x : Fin n → E),
    (∀ i, (Φ i,b i) ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, ‖x i‖ = 1) ∧
    ∑ i, w i • Φ i (atom (x i)) = Y.1 ∧ ∑ i, w i*b i = Y.2.1 ∧
    ∑ i, w i * mass (Φ i) = Y.2.2

variable {A : Family E F} {Y : Triple F}

lemma triple_sum {n : ℕ} (z : Fin n → (↥A) × ↥(sphere (0:E) 1)) (w : Fin n → ℝ) :
    ∑ i, w i • generator A (z i) =
      (∑ i, w i • (z i).1.val.1 (atom (z i).2.val),
       ∑ i, w i * (z i).1.val.2, ∑ i, w i * mass (z i).1.val.1) := by
  apply Prod.ext
  · rw [Prod.fst_sum]; rfl
  rw [Prod.snd_sum]
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

lemma Realizes.mem {n : ℕ} (h : Realizes A Y n) : Y ∈ dataCone A := by
  obtain ⟨Φ,b,w,x,ha,hw,hx,hv,hd,hc⟩ := h
  let z := fun i => ((⟨(Φ i,b i),ha i⟩ : ↥A),(⟨x i,by
    rw [mem_sphere,dist_zero_right,hx]⟩ : ↥(sphere (0:E) 1)))
  refine ⟨n,z,w,hw,?_⟩
  rw [triple_sum]
  exact Prod.ext hv (Prod.ext hd hc)

theorem reduce_triple (h : Y ∈ dataCone A) :
    ∃ n ≤ finrank ℝ (Sym F)+2, Realizes A Y n := by
  obtain ⟨n,z,w,hn,hw,he⟩ := Conic.bounded h
  rw [triple_sum] at he
  have hh : finrank ℝ (Triple F) = finrank ℝ (Sym F)+2 := by
    simp [Triple,finrank_prod]
  refine ⟨n,hn.trans_eq hh,fun i => (z i).1.val.1,fun i => (z i).1.val.2,w,
    fun i => (z i).2.val,fun i => (z i).1.property,hw,fun i => ?_,congrArg Prod.fst he,
    congrArg (fun r => r.2.1) he,congrArg (fun r => r.2.2) he⟩
  exact (dist_zero_right _).symm.trans (mem_sphere.mp (z i).2.property)

theorem representation_iff :
    Y ∈ dataCone A ↔ ∃ n ≤ finrank ℝ (Sym F)+2, Realizes A Y n :=
  ⟨reduce_triple,fun ⟨_,_,h⟩ => h.mem⟩

end

end StructureCompetition.MomentComparison
