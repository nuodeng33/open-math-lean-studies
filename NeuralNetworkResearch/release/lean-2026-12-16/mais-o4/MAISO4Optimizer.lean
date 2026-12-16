import MAISO4Pinning

/-! # Exact fixed-q optimizer and strict threshold for the unrestricted endpoint -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K : ℝ} {W : W3} {b : X3} {i j k : Fin 3}

theorem strict_benchmark (h : Reference q K) : 2*ref q < q^2/3 := by
  have ht : NearRow 1 (-1) 0 0 := by
    intro x _
    norm_num [Shell,Prod.le_def]
  have he := pair_strong h ht
  rw [standard h.hq.le (by linarith [h.hu])] at he
  have hq := h.hq
  have hp := h.bias
  unfold penalty off at he
  linarith only [he,mul_le_mul_of_nonneg_right h.ht (show 0 ≤ q*(1-A q)^2 by positivity),
      mul_nonneg hq.le (sq_nonneg (1-A q)),mul_pos hq (sq_pos_of_pos hp)]

structure Regime (q K : ℝ) : Prop extends Reference q K where
  interior : B q < A q
  cover : ∀ W b, Low q W b → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Patch K W b i j k

theorem regimes : ∃ K, ∀ᶠ q in small, Regime q K := by
  obtain ⟨K,h⟩ := references
  refine ⟨K,?_⟩
  filter_upwards [h,branch,patch_exists K] with q hq hb he using
    ⟨hq,hb.2.2.2.2.1,he⟩

theorem Regime.lower (h : Regime q K) (W : W3) (b : X3) :
    2*ref q ≤ tiedRisk (1-q) W b := by
  rcases le_total (q^2/3) (tiedRisk (1-q) W b) with he|he
  · exact (benchmark h.toReference).trans he
  obtain ⟨i,j,k,hij,hik,hjk,hp⟩ := h.cover W b ⟨h.hq,h.hu,he⟩
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg h.hq.le (by norm_num)) (center_pos q W b i j k)))
    (mul_nonneg (by positivity) (disp_pos W i j k))).trans (pinning h.toReference hij hik hjk hp)

theorem Regime.exact (h : Regime q K) : P q 1 = 2*ref q := by
  obtain ⟨W,b,_,he⟩ := attainment 2 3 (show 0 ≤ 1-q by linarith [h.hu])
    (by linarith [h.hq]) zero_le_one le_rfl
  exact le_antisymm (reference_upper h.toReference h.interior.le) ((h.lower W b).trans_eq he)

def Blueprint (q : ℝ) (W : W3) (b : X3) (i j k : Fin 3) :=
  G W i i = A q ∧ G W j j = A q ∧ G W k k = 1 ∧
  G W i j = -A q ∧ G W i k = 0 ∧ G W j k = 0 ∧ b i = B q ∧ b j = B q ∧ b k = 0

theorem Blueprint.of_vanishing (hp : Patch K W b i j k)
    (h₁ : centerError q W b i j k = 0) (h₂ : disp W i j k = 0) :
    Blueprint q W b i j k := by
  unfold disp at h₂
  have hx : G W i k = 0 := sq_eq_zero_iff.mp (by
    nlinarith only [h₂,sq_nonneg (G W i k),sq_nonneg (G W j k)])
  have hy : G W j k = 0 := sq_eq_zero_iff.mp (by
    nlinarith only [h₂,sq_nonneg (G W i k),sq_nonneg (G W j k)])
  simp only [centerError,penalty,hx,hy,off,zero_mul,zero_add] at h₁
  have he {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a+b = 0) : a=0 ∧ b=0 :=
    by constructor <;> linarith
  obtain ⟨hij,hk⟩ := he (by positivity) (by positivity) h₁
  obtain ⟨hi,hj⟩ := he (by positivity) (by positivity) hij
  have hh (x y u v : ℝ) (h : (x-y)^2 + (u-v)^2 = 0) : x = y ∧ u = v := by
    obtain ⟨h₁,h₂⟩ := he (sq_nonneg _) (sq_nonneg _) h
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h₁),sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)⟩
  obtain ⟨e₁,f₁⟩ := hh _ _ _ _ hi
  obtain ⟨e₂,f₂⟩ := hh _ _ _ _ hj
  obtain ⟨e₃,f₃⟩ := hh (G W k k) 1 (b k) 0 (by simpa using hk)
  refine ⟨e₁,e₂,e₃,?_,hx,hy,f₁,f₂,f₃⟩
  have ht := hp.opening (A q)
  have hn := G_bound W i j
  rw [e₁,e₂,hx,hy] at ht
  rw [e₁,e₂] at hn
  linarith

theorem endpoint (h : Regime q K) (W : W3) (b : X3) :
    tiedRisk (1-q) W b = P q 1 ↔
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Blueprint q W b i j k := by
  rw [h.exact]
  constructor
  · intro he
    obtain ⟨i,j,k,ij,ik,jk,hp⟩ := h.cover W b
      ⟨h.hq,h.hu,he.trans_le (benchmark h.toReference)⟩
    refine ⟨i,j,k,ij,ik,jk,Blueprint.of_vanishing hp ?_ ?_⟩
    · have hh := pinning h.toReference ij ik jk hp
      obtain h₁|h₁ := (center_pos q W b i j k).eq_or_lt
      · exact h₁.symm
      · linarith only [he,hh,mul_pos h.hq h₁,mul_nonneg (sq_nonneg q) (disp_pos W i j k)]
    · have hh := pinning h.toReference ij ik jk hp
      obtain h₁|h₁ := (disp_pos W i j k).eq_or_lt
      · exact h₁.symm
      · linarith only [he,hh,mul_nonneg h.hq.le (center_pos q W b i j k),
          mul_pos (sq_pos_of_pos h.hq) h₁]
  · rintro ⟨i,j,k,ij,ik,jk,ha,hb,hc,hd,he,hf,hi,hj,hk⟩
    have hq := h.hq.le
    have hu : q ≤ 1 := by linarith only [h.hu]
    have hp := h.bias.trans h.interior
    rw [triple_cost hq hu W b i j k ij ik jk,ha,hb,hc,hd,he,hf,hi,hj,hk,single_zero hq hu,
      add_zero,L_zero hq hu,core_exact hq hu hp (by linarith) h.bias.le
      (by linarith [h.interior]) (by linarith [h.bias])]
    exact (two_mul _).symm

theorem high_sparse : ∀ᶠ q in small, P q 1 = 2*ref q ∧ P q 1 < q^2/3 ∧
    ∀ W b, tiedRisk (1-q) W b = P q 1 ↔
       ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Blueprint q W b i j k := by
  obtain ⟨K,hK⟩ := regimes
  filter_upwards [hK] with q h using
    ⟨h.exact, h.exact.trans_lt (strict_benchmark h.toReference),endpoint h⟩

#print axioms high_sparse
#print axioms endpoint

end
end MAIS.O4.Endpoint
