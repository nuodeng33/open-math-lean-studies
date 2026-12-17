module

public import O5Lipschitz
public import O5Cube

@[expose] public section

/-! Euclidean cube inside the manuscript's positive-correlation basin. -/
open Real Set Filter Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial
  MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow MAIS.SelectionNonDirac
  MAIS.SelectionAllOff MAIS.SelectionGaussianSupport MAIS.SelectionSupport
open scoped NNReal ENNReal
namespace MAIS.SelectionGaussianQuantitative
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

abbrev Coord (I G : Type*) := Fin 3 × I × G
abbrev X (I G : Type*) := EuclideanSpace ℝ (Coord I G)
def tables (x : X I G) : Params I G := init (WithLp.ofLp x)
def pack (p : Params I G) : X I G :=
  WithLp.toLp 2 (fun ⟨i,j,a⟩ => if i = 0 then p.1 j a else if i = 1 then p.2.1 j a else p.2.2 j a)

omit [Group G] [Fintype I] [Fintype G] in
@[simp] theorem tables_smul (r : ℝ) (x : X I G) : tables (r • x) = r • tables x := rfl
set_option linter.unusedSectionVars false in
omit [Group G] in
@[simp] theorem tables_sub (x y : X I G) : tables (x-y) = tables x - tables y := rfl

omit [Group G] [Fintype I] [Fintype G] in
@[simp] theorem tables_pack (p : Params I G) : tables (pack p) = p := by
  simp [tables,pack,init]

omit [Group G] in
theorem tables_sq (x : X I G) : normSq (tables x) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fintype.sum_prod_type,Fin.sum_univ_three]
  unfold normSq networkSqNorm parameterSqNorm sqNorm tables init
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]

omit [Group G] in
theorem radius_eq (x : X I G) : radius (tables x) = ‖x‖ := by
  rw [radius,tables_sq,Real.sqrt_sq (norm_nonneg _)]

def corr (p : Params I G) := networkCorrelation p.1 p.2.1 p.2.2

theorem corr_lip {x y : X I G} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |corr (tables x) - corr (tables y)| ≤ 8 * ‖x-y‖ := by
  have h := correlation_lip (tables x) (tables y)
  rw [← tables_sub,radius_eq,radius_eq,radius_eq,hx,hy] at h
  norm_num at h
  exact h

section Norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize_closeness (x y : E) (hy : ‖y‖ = 1) {r δ : ℝ} (hr : 0 < r)
    (hδ : δ < 1/2) (h : ‖x-r • y‖ < r*δ) :
    0 < ‖x‖ ∧ ‖x‖ ≤ (3/2)*r ∧ ‖(‖x‖)⁻¹ • x - y‖ < 2*δ := by
  have hry : ‖r • y‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hy,mul_one]
  have hd : |‖x‖-r| < r*δ := (by simpa only [hry] using abs_norm_sub_norm_le x (r • y) :
    |‖x‖-r| ≤ ‖x-r • y‖).trans_lt h
  have hp : 0 < ‖x‖ := by nlinarith [(abs_lt.mp hd).1]
  have hR : ‖x‖ ≤ (3/2)*r := by nlinarith [(abs_lt.mp hd).2]
  have e₁ : ‖(‖x‖)⁻¹ • x - r⁻¹ • x‖ = |‖x‖-r| / r := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    have he : ((‖x‖)⁻¹ - r⁻¹) = (r-‖x‖)/(‖x‖*r) := by field_simp
    rw [he,abs_div,abs_of_pos (mul_pos hp hr),abs_sub_comm]
    field_simp
  have e₂ : ‖r⁻¹ • x-y‖ = ‖x-r • y‖ / r := by
    nth_rw 1 [← one_smul ℝ y]
    rw [← inv_mul_cancel₀ hr.ne', ← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  refine ⟨hp,hR,?_⟩
  calc
    _ ≤ ‖(‖x‖)⁻¹ • x - r⁻¹ • x‖ + ‖r⁻¹ • x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < _ := by
      rw [e₁,e₂]
      have g₁ := (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hd : |‖x‖-r| < δ*r)
      have g₂ := (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using h : ‖x-r • y‖ < δ*r)
      linarith
end Norm

variable [Nonempty I] [Nontrivial G] [DecidableEq G]

def spike (i : I) [DecidableEq I] : Params I G :=
  (fun j => if j = i then spikeInput else 0,
   fun j => if j = i then spikeInput else 0,
   fun j => if j = i then spikeOutput else 0)

omit [Nonempty I] [Nontrivial G] in
theorem spike_energy (i : I) [DecidableEq I] :
    normSq (spike (G:=G) i) = 2*(Fintype.card G : ℝ)+1 := by
  unfold normSq networkSqNorm spike
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa using (relu_spike_parameterSqNorm (G:=G))
  · intro j _ hj
    simp [hj,parameterSqNorm,sqNorm]

omit [Nonempty I] [Nontrivial G] in
theorem spike_corr (i : I) [DecidableEq I] :
    corr (spike (G:=G) i) =
      2 * (1 - 1 / (Fintype.card G : ℝ)) / (Fintype.card G : ℝ)^2 := by
  unfold corr networkCorrelation spike
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa using (relu_spike_correlation (G:=G))
  · intro j _ hj
    simp [hj,correlation,MAIS.Decay.center,MAIS.Decay.mean]

omit [Group G] [DecidableEq G] in
theorem κ_small : κ G < 1 := by
  have hg : (1:ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  have hpos : 0 < (Fintype.card G : ℝ)^3 * (2 * Fintype.card G + 1) := by positivity
  rw [κ,div_lt_iff₀ hpos,one_mul]
  have h3 : (1:ℝ) ≤ (Fintype.card G : ℝ)^3 := by
    exact one_le_pow₀ hg.le
  nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ (2:ℝ)*Fintype.card G + 1 by positivity)]

theorem exists_spike_direction : ∃ e : X I G, ‖e‖ = 1 ∧ corr (tables e) = κ G := by
  classical
  obtain ⟨i⟩ : Nonempty I := inferInstance
  let x := pack (spike (G:=G) i)
  have hx2 : ‖x‖^2 = 2*(Fintype.card G : ℝ)+1 := by
    rw [← tables_sq,tables_pack,spike_energy]
  have hx : 0 < ‖x‖ := by
    by_contra! h
    nlinarith only [hx2,h,norm_nonneg x,Nat.cast_nonneg (α:=ℝ) (Fintype.card G)]
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  rw [tables_smul]
  have h := networkCorrelation_scale (tables x).1 (tables x).2.1 (tables x).2.2 (inv_pos.mpr hx).le
  change corr ((‖x‖)⁻¹ • tables x) = κ G
  rw [show corr ((‖x‖)⁻¹ • tables x) = (‖x‖)⁻¹^2*corr (tables x) from h]
  rw [inv_pow,hx2,show tables x = spike (G:=G) i from tables_pack _,spike_corr]
  unfold κ
  have hg : 0 < (Fintype.card G : ℝ) := by positivity
  field_simp

def r0 (G : Type*) [Fintype G] := sqrt (κ G / 4)
def δ0 (G : Type*) [Fintype G] := κ G / 128
def n (I G : Type*) [Fintype I] [Fintype G] := Fintype.card (Coord I G)
def h0 (I G : Type*) [Fintype I] [Fintype G] := r0 G * δ0 G / sqrt (n I G)

omit [Nonempty I] [DecidableEq G] in
theorem ball_basin {e : X I G} (he : ‖e‖ = 1) (hc : corr (tables e) = κ G)
    {a : ℝ} (ha : a ≤ κ G/2) {x : X I G} (hx : ‖x-r0 G • e‖ < r0 G*δ0 G) :
    WithLp.ofLp x ∈ basin a := by
  have hκ := κ_pos G
  have hr : 0 < r0 G := sqrt_pos.mpr (div_pos hκ (by norm_num))
  have hδ : δ0 G < 1/2 := by unfold δ0; linarith [κ_small (G:=G)]
  obtain ⟨hxp,hxR,hClose⟩ := normalize_closeness x e he hr hδ hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxp),inv_mul_cancel₀ hxp.ne']
  have hC := corr_lip hy he
  rw [hc] at hC
  have hc' : 7*κ G/8 < corr (tables y) := by
    unfold δ0 at hClose
    linarith [(abs_le.mp hC).1]
  have hs : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxp
  have hR : ‖x‖^2 ≤ 9 * κ G/16 := by
    have he' := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    rw [mul_pow, r0, sq_sqrt (by positivity)] at he'
    linarith
  have hy' : normSq (tables y) = 1 := by rw [tables_sq,hy,one_pow]
  have H := scaled_taylor_upper a (tables y) hy' hs.le
  have hi : tables x = ‖x‖ • tables y := by
    rw [← tables_smul]
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ hxp.ne',one_smul]
  have ho : objective a (tables x) =
      logitScaleObjective a (tables y).1 (tables y).2.1 (tables y).2.2 (‖x‖^2) := by
    rw [hi]
    exact (logitScaleObjective_eq_decayObjective a (tables y).1 (tables y).2.1 (tables y).2.2 (norm_nonneg x)).symm
  change objective a (tables x) < objective a (0 : Params I G)
  rw [ho,show objective a (0 : Params I G) = log (Fintype.card G : ℝ) from decayObjective_zero a]
  refine H.trans_lt ?_
  change log _ + ‖x‖^2*(a-corr (tables y)) + (‖x‖^2)^2/2 < _
  have hn : a-corr (tables y) + ‖x‖^2/2 < 0 := by linarith
  nlinarith only [mul_neg_of_pos_of_neg hs hn]

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.ball_basin
