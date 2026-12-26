module
public import Encoder
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set
variable {s : ℕ}
noncomputable section
private def linearPay {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i,c i • LinearMap.proj i
private theorem linearPay_apply {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    linearPay c x = ∑ i,c i*x i := by
  simp [linearPay,LinearMap.sum_apply,LinearMap.smul_apply]

def lossMat (σ τ : Word s) (i : Fin s) : ℝ := if σ i=τ i then 0 else 1
def bitPay {T : Finset (Word s)} (σ : Word s) (a : T → ℝ) (i : Fin s) : ℝ :=
  ∑ t : T, a t * lossMat σ t i
private def payoff {T : Finset (Word s)} (σ : Word s) (a : T → ℝ) (w : Fin s → ℝ) : ℝ :=
  ∑t : T,disagreement w σ t * a t
private theorem payoff_dual {T : Finset (Word s)} (σ : Word s) (a : T → ℝ) (w : Fin s → ℝ) :
    payoff σ a w = ∑i,bitPay σ a i * w i := by
  simp only [payoff,bitPay,disagreement,Finset.sum_mul]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro τ _
  unfold lossMat;split <;> ring
def mix (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i,0≤w i) ∧ (∑i,w i)=1}
private theorem mix_single {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    (Pi.single j 1 : ι → ℝ) ∈ mix ι := by
  refine ⟨fun i => ?_,?_⟩
  · simp only [Pi.single_apply]; split <;> norm_num
  · simp [Pi.single_apply]
private theorem mix_compact (ι : Type*) [Fintype ι] : IsCompact (mix ι) := by
  have hclosed : IsClosed (mix ι) := by
    change IsClosed ({x : ι → ℝ | ∀ i,0≤x i} ∩ {x : ι → ℝ | (∑i,x i)=1})
    apply IsClosed.inter
    · rw [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc (α:=ι → ℝ) (a:=0) (b:=1)) hclosed
  intro x hx
  refine ⟨hx.1,fun i => ?_⟩
  have e := Finset.single_le_sum (s:=univ) (f:=x) (fun j _ => hx.1 j) (mem_univ i)
  simpa only [hx.2,Pi.one_apply] using e
private theorem simplex_convex {ι : Type*} [Fintype ι] : Convex ℝ (mix ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,
       hx.2,hy.2,mul_one,hab]

/-- All thresholds, including menus with loss above one half. For each fixed input,
the encoder weights depend only on that input (not the adversary coordinate weights). -/
theorem encoder_all_thresholds (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) (D : ℝ) :
    sSup (cubeValues T ht) ≤ D ↔
      ∀ σ : Word s, ∃ l : Word s → ℝ, (∀τ ∈ T,0 ≤ l τ) ∧ (∑τ∈T,l τ)=1 ∧
        ∀i,bitError T l σ i ≤ D := by
  refine ⟨?_,loss_of_encoder hs T ht⟩
  intro hD σ
  have hx : (mix T).Nonempty := by
    obtain ⟨t,ht⟩ := ht; exact ⟨_,mix_single (⟨t,ht⟩ : T)⟩
  have hy : (mix (Fin s)).Nonempty := ⟨_,mix_single (⟨0,hs⟩ : Fin s)⟩
  have ex (w : Fin s → ℝ) : (fun a : T → ℝ => payoff σ a w) =
      linearPay (fun t : T => disagreement w σ t) := by
    funext a; exact (linearPay_apply _ _).symm
  have ey (a : T → ℝ) : (fun w : Fin s → ℝ => payoff σ a w) = linearPay (bitPay σ a) := by
    funext w; rw [payoff_dual,linearPay_apply]
  obtain ⟨a,ha,b,hb,hsad⟩ := Sion.exists_isSaddlePointOn (f:=payoff (T:=T) σ) hx
    simplex_convex (mix_compact T)
    (fun w _ => by rw [ex]; exact (linearPay _).continuous_of_finiteDimensional.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun w _ => by rw [ex];exact ((linearPay _).convexOn simplex_convex).quasiconvexOn)
    simplex_convex hy (mix_compact (Fin s))
    (fun a _ => by rw [ey]; exact (linearPay _).continuous_of_finiteDimensional.upperSemicontinuous.upperSemicontinuousOn _)
    (fun a _ => by rw [ey]; exact ((linearPay _).concaveOn simplex_convex).quasiconcaveOn)
  obtain ⟨τ,hτ,hl⟩ := (exists_good_word_iff hs T ht D).mp hD σ b hb.1 hb.2
  let u : T := ⟨τ,hτ⟩
  have hu : payoff σ (Pi.single u 1) b = disagreement b σ τ := by
    classical
    simp [payoff,Pi.single_apply,u]
  let l (t : Word s) := if h : t ∈ T then a ⟨t,h⟩ else 0
  have ll (t : T) : l t = a t := by simp [l,t.property]
  have hsum : (∑t∈T,l t)=1 := by
    rw [←Finset.sum_attach T]
    simpa only [ll,Finset.attach_eq_univ] using ha.2
  refine ⟨l,fun t h => by simpa [l,h] using ha.1 ⟨t,h⟩,hsum,?_⟩
  intro i
  have hpay := hsad _ (mix_single u) _ (mix_single i)
  rw [hu,payoff_dual] at hpay
  classical
  have hsingle : (∑ j,bitPay σ a j * (Pi.single i 1 : Fin s → ℝ) j) = bitPay σ a i := by
    simp [Pi.single_apply]
  rw [hsingle] at hpay
  have hbit : bitError T l σ i = bitPay σ a i := by
    rw [bitError,←Finset.sum_attach T,bitPay]
    simp only [Finset.attach_eq_univ,ll]
    apply Finset.sum_congr rfl;intro t _
    unfold lossMat;split <;> ring
  exact hbit ▸ hpay.trans hl
/-- Probability simplex on the actual menu-index type. -/
def encoderSimplex (T : Finset (Word s)) : Set (T → ℝ) := mix T
/-- The worst bit for one fixed input, evaluated against one actual mixing distribution. -/
def worstBit (hs : 0<s) {T : Finset (Word s)} (σ : Word s) (a : T → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin s)).sup' ⟨⟨0,hs⟩,Finset.mem_univ _⟩ (bitPay σ a)
def rowMin (hs : 0<s) (T : Finset (Word s)) (σ : Word s) : ℝ :=
  sInf (worstBit hs σ '' encoderSimplex T)

theorem row_min_attained (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) (σ : Word s) :
   IsLeast (worstBit hs σ '' encoderSimplex T) (rowMin hs T σ) := by
  have hh : (encoderSimplex T).Nonempty := by
    obtain ⟨t,ht'⟩ := ht
    exact ⟨_,mix_single (⟨t,ht'⟩ : T)⟩
  have hcont : Continuous (worstBit hs σ : (T → ℝ) → ℝ) := by
    apply Continuous.finset_sup'_apply
    intro i _
    exact continuous_finsetSum _ fun t _ => (continuous_apply t).mul continuous_const
  obtain ⟨a,ha,hm⟩ := (mix_compact T).exists_isMinOn hh hcont.continuousOn
  have he : IsLeast (worstBit hs σ '' encoderSimplex T) (worstBit hs σ a) :=
    ⟨⟨a,ha,rfl⟩,by rintro _ ⟨c,hc,rfl⟩; exact hm hc⟩
  simpa only [rowMin,he.csInf_eq] using he

private theorem row_iff (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty)
    (σ : Word s) (D : ℝ) : rowMin hs T σ ≤ D ↔
      ∃ l : Word s → ℝ, (∀τ∈T,0≤l τ) ∧ (∑τ∈T,l τ)=1 ∧ ∀i,bitError T l σ i ≤ D := by
  classical
  have tr (l : Word s → ℝ) (i : Fin s) :
      bitError T l σ i = bitPay σ (fun t : T => l t) i := by
    rw [bitError,←Finset.sum_attach T,bitPay]
    simp only [Finset.attach_eq_univ]
    apply Finset.sum_congr rfl;intro t _
    unfold lossMat;split <;> ring
  have hn := row_min_attained hs T ht σ
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := hn.1
    let l (t : Word s) := if h : t ∈ T then a ⟨t,h⟩ else 0
    have ee : (fun t : T => l t) = a := by funext t; simp [l,t.property]
    refine ⟨l,fun t ht' => by simpa [l,ht'] using ha.1 ⟨t,ht'⟩,?_,?_⟩
    · rw [←Finset.sum_attach T,Finset.attach_eq_univ];exact ee.symm ▸ ha.2
    · intro i; rw [tr,ee];exact (Finset.le_sup' (f:=bitPay σ a) (Finset.mem_univ i)).trans (he.trans_le h)
  · rintro ⟨l,hpos,hsum,he⟩
    let a (t : T) := l t
    have ha : a ∈ encoderSimplex T := by
      refine ⟨fun t => hpos t t.property,?_⟩
      rw [←Finset.sum_attach T,Finset.attach_eq_univ] at hsum; exact hsum
    apply (hn.2 ⟨a,ha,rfl⟩).trans
    apply Finset.sup'_le; intro i _
    exact (tr l i) ▸ he i

/-- Equation (2): max over inputs, attained minimum over probability distributions on
the menu, and maximum over bits, all with the original 0/1 disagreement loss. -/
theorem minimax_value (hs : 0<s) (T : Finset (Word s)) (ht : T.Nonempty) :
    sSup (cubeValues T ht) =
      (univ : Finset (Word s)).sup' univ_nonempty (rowMin hs T) := by
  apply le_antisymm
  · apply (encoder_all_thresholds hs T ht _).mpr
    intro σ;exact (row_iff hs T ht σ _).mp (Finset.le_sup' (f:=rowMin hs T) (Finset.mem_univ σ))
  · apply Finset.sup'_le; intro σ _
    exact (row_iff hs T ht σ _).mpr ((encoder_all_thresholds hs T ht _).mp le_rfl σ)

end
end StructureCompetition.Angular.WeightedCube
