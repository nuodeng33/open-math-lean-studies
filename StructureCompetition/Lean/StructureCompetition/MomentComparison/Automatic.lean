module

public import StructureCompetition.MomentComparison.SemiTests

/-! From arbitrarily long tests with no cost constraint to the uniform power law. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {A : Family E F} {T : Set F}

/-- The original test (12), with no cost or length restriction. -/
def Approximates (A : Family E F) (T : Set F) :=
  ∀ p ∈ T, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (Φ : Fin n → Sym E →ₗ[ℝ] Sym F) (b w : Fin n → ℝ) (x : Fin n → E),
      (∀ i, (Φ i,b i) ∈ A) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, ‖x i‖ = 1) ∧
      nuclear (atom p - ∑ i, w i • Φ i (atom (x i))) + ∑ i, w i*b i < ε

theorem approximates_iff : Approximates A T ↔ Generates A T := by
  constructor
  · intro h p hp ε he
    obtain ⟨n,Φ,b,w,x,ha,hw,hx,hf⟩ := h p hp ε he
    let Y : Triple F := (∑ i, w i • Φ i (atom (x i)),∑ i, w i*b i,∑ i, w i * mass (Φ i))
    have hy : Realizes A Y n := ⟨Φ,b,w,x,ha,hw,hx,rfl,rfl,rfl⟩
    exact ⟨Y.2.2,Y,hy.mem,hf,le_rfl⟩
  intro h p hp ε he
  obtain ⟨_,Y,hy,hf,_⟩ := h p hp ε he
  obtain ⟨n,_,Φ,b,w,x,ha,hw,hx,hs,hb,_⟩ := reduce_triple hy
  exact ⟨n,Φ,b,w,x,ha,hw,hx,by rw [hs,hb]; exact hf⟩

theorem Approximates.on_closure (h : Approximates A T) : Approximates A (closure T) :=
  approximates_iff.mpr (approximates_iff.mp h).on_closure

/-- The coefficient and exponent are fixed before either cone or its worst direction. -/
theorem semialgebraic_comparison (ha : Semi (fun z => z ∈ A))
    (ht : T ⊆ sphere 0 1) (hs : Semi (fun p => p ∈ T)) (h : Approximates A T) :
    ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧
      ∀ (K : Cone E) (L : Cone F), Controlled K L A →
      ∀ p ∈ T, L.miss p = L.error →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → L.error^2 ≤ ε + C * ε ^ (-(a:ℝ)) * K.ratio) ∧
      (K.error^2 ≤ 1/2 → L.error ≤
        Real.sqrt (1+C) * (2:ℝ)^(1/(2+2*(a:ℝ))) * K.error^(1/((a:ℝ)+1))) := by
  obtain ⟨D,a,hd⟩ := (approximates_iff.mp h).envelope ht ha hs
  refine ⟨D*2^a,a,one_le_mul_of_one_le_of_one_le hd.1 (one_le_pow₀ (by norm_num)),?_⟩
  intro K L hc p hp hw
  have hu : ‖p‖ = 1 := (dist_zero_right p).symm.trans (mem_sphere.mp (ht hp))
  exact ⟨fun _ => hd.compare hc hu hp hw,hd.explicit hc hu hp hw⟩

end

end StructureCompetition.MomentComparison
