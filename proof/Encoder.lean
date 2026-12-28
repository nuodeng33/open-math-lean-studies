module
public import Hull

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set
variable {s : ℕ}
noncomputable section
theorem vertex_injective : Function.Injective (vertex : Word s → (Fin s → ℝ)) := by
  intro σ τ h
  funext i
  have e := congrFun h i
  change signBit (σ i) = signBit (τ i) at e
  cases hx : σ i <;> cases hy : τ i <;> simp_all [signBit] <;> norm_num at e

/-- Pull a distribution on vertex points back to the actual Boolean words. -/
theorem word_hull_mixture (T : Finset (Word s)) {x : Fin s → ℝ} (hx : x ∈ menuHull T) :
    ∃ l : Word s → ℝ, (∀ τ ∈ T, 0 ≤ l τ) ∧ (∑ τ ∈ T,l τ)=1 ∧
        ∀ i, ∑ τ ∈ T, l τ * signBit (τ i) = x i := by
  classical
  change x ∈ convexHull ℝ (vertex '' (T : Set (Word s))) at hx
  rw [← Finset.coe_image] at hx
  obtain ⟨u,hpos,hsum,he⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨fun τ => u (vertex τ),fun τ hτ => hpos _ (mem_image_of_mem _ hτ),?_,?_⟩
  · rw [sum_image (fun _ _ _ _ he => vertex_injective he)] at hsum
    exact hsum
  · intro i
    rw [sum_image (fun _ _ _ _ he => vertex_injective he)] at he
    have ee := congrFun he i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vertex] using ee

def bitError (T : Finset (Word s)) (l : Word s → ℝ) (σ : Word s) (i : Fin s) : ℝ :=
    ∑ τ ∈ T, if σ i = τ i then 0 else l τ
theorem bit_error_complement (T : Finset (Word s)) (l : Word s → ℝ) (σ : Word s) (i : Fin s) :
    2*bitError T l σ i = (∑τ∈T,l τ) - signBit (σ i) * (∑τ∈T,l τ * signBit (τ i)) := by
  rw [bitError,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro τ _
  cases σ i <;> cases τ i <;> simp [signBit] <;> ring

/-- Original deterministic decoder: the random choice of the word alone is sufficient
to make every individual bit error exactly D, on each fixed input word. -/
theorem exact_bit_mixture (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty)
    {D : ℝ} (hhalf : D≤1/2) (hD : sSup (cubeValues T ht) ≤ D) (σ : Word s) :
    ∃ l : Word s → ℝ, (∀τ ∈ T,0 ≤ l τ) ∧ (∑τ∈T,l τ)=1 ∧ ∀i,bitError T l σ i=D := by
  let x (i : Fin s) := (1-2*D)*signBit (σ i)
  have hc : 0 ≤ 1-2*D := by linarith
  have hx : x ∈ cubeBox s (1-2*D) := by
    intro i
    have hi : |signBit (σ i)|=1 := by cases σ i <;> norm_num [signBit]
    simp [x,abs_mul,hi,abs_of_nonneg hc]
  obtain ⟨l,hn,hm,he⟩ := word_hull_mixture T ((convex_hull_criterion hs T ht hhalf).mp hD hx)
  refine ⟨l,hn,hm,fun i => ?_⟩
  have h := bit_error_complement T l σ i
  rw [hm,he] at h
  dsimp only [x] at h
  cases b : σ i <;> rw [b] at h <;> norm_num [signBit] at h <;> linarith

theorem double_average (T : Finset (Word s)) (l : Word s → ℝ) (σ : Word s) (w : Fin s → ℝ) :
    ∑τ∈T,l τ * disagreement w σ τ = ∑i,w i * bitError T l σ i := by
  simp only [disagreement,bitError,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro τ _
  split <;> ring

/-- Pointwise randomized encoders with deterministic decoder, no shared randomness,
imply the original adversarial weighted-disagreement error bound. -/
theorem loss_of_encoder (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) {D : ℝ}
    (hm : ∀ σ : Word s, ∃ l : Word s → ℝ, (∀τ ∈ T,0 ≤ l τ) ∧ (∑τ∈T,l τ)=1 ∧
      ∀i,bitError T l σ i ≤ D) : sSup (cubeValues T ht) ≤ D := by
  rw [exists_good_word_iff hs]
  intro σ w hw hsum
  obtain ⟨l,hn,hl,herr⟩ := hm σ
  obtain ⟨τ,hτ,he⟩ := exists_mem_eq_inf' ht (disagreement w σ)
  refine ⟨τ,hτ,?_⟩
  calc
    disagreement w σ τ = ∑t ∈ T,l t * disagreement w σ τ := by rw [←Finset.sum_mul,hl,one_mul]
    _ ≤ ∑t ∈ T,l t * disagreement w σ t := by
      apply Finset.sum_le_sum; intro t htt
      exact mul_le_mul_of_nonneg_left (he ▸ inf'_le (f:=disagreement w σ) htt) (hn t htt)
    _ = _ := double_average T l σ w
    _ ≤ ∑i,w i * D := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (herr i) (hw i)
    _ = D := by rw [←Finset.sum_mul,hsum,one_mul]

theorem encoder_threshold_iff (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty)
    {D : ℝ} (hhalf : D≤1/2) :
    sSup (cubeValues T ht) ≤ D ↔
      ∀ σ : Word s, ∃ l : Word s → ℝ, (∀τ ∈ T,0 ≤ l τ) ∧ (∑τ∈T,l τ)=1 ∧
        ∀i,bitError T l σ i ≤ D := by
  refine ⟨fun hd σ => ?_,loss_of_encoder hs T ht⟩
  obtain ⟨l,hn,hm,he⟩ := exact_bit_mixture hs T ht hhalf hd σ
  exact ⟨l,hn,hm,fun i => (he i).le⟩
end
end StructureCompetition.Angular.WeightedCube
