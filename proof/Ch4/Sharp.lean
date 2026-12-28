module

public import Ch4.RegularLower
public import PairLaurent.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Chapter 4 §§4.5–4.6. The residual uses the Euclidean norm on the
three exterior coordinates. The sharp family retains the literal regular
prefix and the same degree-twelve input at every point. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Polynomial
noncomputable section

def exterior (v w : Triple) : Triple :=
  ![v 0*w 1-v 1*w 0,v 0*w 2-v 2*w 0,v 1*w 2-v 2*w 1]

def loss (z : Data) (q : ℝ × ℝ) : ℝ :=
  |q.2*z.2.1 2+q.1*z.1 4| + |q.2*z.2.1 3+q.1*z.1 7| +
    ‖eucl (exterior (x z) (hom z q.1 q.2))‖

def eta (G D : ℝ[X]) :=
  |PairLaurent.errorB G D| + sInf (loss (recover (PairLaurent.corrected G D) D) '' circle)

theorem loss_nonneg (z : Data) (q : ℝ × ℝ) : 0 ≤ loss z q :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)

theorem loss_min (z : Data) : ∃ q ∈ circle, loss z q = sInf (loss z '' circle) ∧
    ∀ r ∈ circle, loss z q ≤ loss z r := by
  have hy : Continuous (fun v : ℝ × ℝ => hom z v.1 v.2) :=
    cont_hom continuous_const continuous_fst continuous_snd
  have hw : Continuous (fun v : ℝ × ℝ => exterior (x z) (hom z v.1 v.2)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [exterior] <;> fun_prop
  have hc : Continuous (loss z) := by
    unfold loss; fun_prop
  have hn : circle.Nonempty := ⟨(1,0),by norm_num [circle]⟩
  obtain ⟨q,hq,hmin⟩ := circle_compact.exists_isMinOn hn hc.continuousOn
  have he : sInf (loss z '' circle) = loss z q :=
    IsLeast.csInf_eq ⟨⟨q,hq,rfl⟩,by rintro _ ⟨r,hr,rfl⟩;exact hmin hr⟩
  exact ⟨q,hq,he.symm,fun _ hr => hmin hr⟩

theorem eta_nonneg (G D : ℝ[X]) : 0 ≤ eta G D := by
  obtain ⟨q,_,he,_⟩ := loss_min (recover (PairLaurent.corrected G D) D)
  rw [eta,←he]
  exact add_nonneg (abs_nonneg _) (loss_nonneg ..)

theorem exterior_zero (v w : Triple) : exterior v w = 0 ↔ parallel v w := by
  constructor
  · intro h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    have h₃ := congrFun h 2
    simp [exterior,sub_eq_zero] at h₁ h₂ h₃
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₁ | exact h₂ | exact h₃ | exact h₁.symm | exact h₂.symm | exact h₃.symm
  intro h
  funext i
  fin_cases i <;> simp [exterior,h 0 1,h 0 2,h 1 2]

theorem loss_zero (z : Data) (q : ℝ × ℝ) : loss z q = 0 ↔ test z q.1 q.2 := by
  rw [loss,add_eq_zero_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (norm_nonneg _),add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero,abs_eq_zero,norm_eq_zero,map_eq_zero_iff eucl eucl.injective,
    exterior_zero,and_assoc]
  rfl

theorem eta_zero {G D : ℝ[X]} (hg : Head 20 G) (hd : Head 12 D) :
    eta G D = 0 ↔ (vec 20 G, vec 12 D) ∈ closure actual := by
  obtain ⟨q,hq,he,hm⟩ := loss_min (recover G D)
  have heq : sInf (loss (recover G D) '' circle) = 0 ↔ criterion (recover G D) := by
    rw [←he,circle_iff]
    constructor
    · exact fun h => ⟨_,hq,(loss_zero _ _).mp h⟩
    rintro ⟨v,hv,h⟩
    exact le_antisymm ((hm v hv).trans_eq ((loss_zero _ _).mpr h)) (loss_nonneg ..)
  have hn : 0 ≤ sInf (loss (recover (PairLaurent.corrected G D) D) '' circle) := by
    obtain ⟨_,_,hh,_⟩ := loss_min (recover (PairLaurent.corrected G D) D)
    exact (loss_nonneg ..).trans_eq hh
  rw [eta,add_eq_zero_iff_of_nonneg (abs_nonneg _) hn,abs_eq_zero,
    actual,joint_iff hg hd,PairLaurent.head_B]
  exact and_congr_right fun h => by simpa [PairLaurent.corrected,h] using heq

def sharpPrefix : Base := ![0,0,0,0,1,0,0,0]
def sharpData (t : ℝ) : Data := (sharpPrefix,![t,0,0,0],![0,0,0,0,t,0])
def sharpD := T sharpPrefix
def sharpG (t : ℝ) := completed (sharpData t)
def sharpPair (t : ℝ) : Ordinary := (vec 20 (sharpG t),vec 12 sharpD)

theorem sharp_polynomials (t : ℝ) :
    let L₀ : ℝ[X] := X^4
    let H₀ : ℝ[X] := X^8 + X^3
    sharpD = H₀*L₀ ∧ sharpG t = sharpD*H₀ + C t*sharpD*X^2 + C t*L₀*X := by
  simp [sharpD,sharpG,sharpData,sharpPrefix,completed,core,writeRows,remainderRows,
    basisRows,T,H,Lp,L,quart,Ω]
  constructor <;> ring

theorem sharp_heads (t : ℝ) : Head 20 (sharpG t) ∧ Head 12 sharpD := by
  refine ⟨?_,T_head _⟩
  simpa [primary,writeAux,sharpG] using primary_head (sharpData t) 0

theorem sharp_recover (t : ℝ) : HeadOK (sharpG t) sharpD ∧
    recover (sharpG t) sharpD = sharpData t := by
  have hf : Fits (sharpData t) (sharpG t) sharpD :=
    ⟨by rw [sharpG,sub_self]; exact Submodule.zero_mem _,
      by change sharpD-sharpD ∈ _; rw [sub_self]; exact Submodule.zero_mem _⟩
  exact hf.unique

theorem sharp_raw (t : ℝ) : raw (sharpPair t) = sharpData t := by
  obtain ⟨hg,hd⟩ := sharp_heads t
  rw [sharpPair,raw,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le,
    normal_fixed hg,normal_fixed hd]
  exact (sharp_recover t).2

theorem sharp_observe (t : ℝ) : observe (sharpPair t) = (0,![t,0,0],![0,t,0]) := by
  rw [observe,sharp_raw]
  simp [sharpData,sharpPrefix,read,atB,x,y,n,c,f,first,second,third]

theorem sharp_regular (t : ℝ) : good (sharpPair t) := by
  obtain ⟨hg,hd⟩ := sharp_heads t
  exact good_of_heads hg hd (by rw [(sharp_recover t).2]; exact one_ne_zero)

theorem sharp_continuous : Continuous sharpPair := by
  have hc : Continuous sharpData := by
    unfold sharpData
    refine continuous_const.prodMk (Continuous.prodMk ?_ ?_)
    all_goals
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  have hg : Continuous (fun t => vec 20 (sharpG t)) := by
    have hi := ((cont_primary 0).vec 20).comp hc
    simpa [Function.comp_def,primary,writeAux,sharpG] using hi
  exact hg.prodMk continuous_const

theorem eucl_axis (a : ℝ) : ‖eucl ![a,0,0]‖ = |a| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,sq_abs]
  change ∑ i : Fin 3, (![a,0,0] i)^2 = _
  simp [Fin.sum_univ_succ]

theorem sharp_eta (t : ℝ) : eta (sharpG t) sharpD ≤ t^2 := by
  obtain ⟨hh,hr⟩ := sharp_recover t
  have h0 := (PairLaurent.head_B _ _).mp hh
  simp only [eta,h0,abs_zero,PairLaurent.corrected,map_zero,zero_mul,add_zero,zero_add,hr]
  obtain ⟨_,_,he,hm⟩ := loss_min (sharpData t)
  rw [← he]
  refine (hm (0,1) (by norm_num [circle])).trans ?_
  have h : loss (sharpData t) (0,1) = ‖eucl ![-(t^2),0,0]‖ := by
    simp [loss,exterior,sharpData,sharpPrefix,x,hom,tC,tJ,ta,tc,tf,sq]
  rw [h,eucl_axis,abs_neg,abs_of_nonneg (sq_nonneg _)]

theorem sharp_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (-1:ℝ) 1, c*|t| ≤ cost (sharpPair t) := by
  obtain ⟨c,hc,h⟩ := lower_regular
    ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).image sharp_continuous)
    (by rintro _ ⟨t,_,rfl⟩;exact sharp_regular t)
  refine ⟨c,hc,?_⟩
  intro t ht
  simpa [regError,sharp_observe,residual,corner_sigma] using h _ (mem_image_of_mem _ ht)

/-- No exponent strictly larger than one half gives the upper estimate,
even on the compact interval of data with the fixed prefix h = 1. -/
theorem sharp_exponent (a : ℝ) (ha : 1/2 < a) (M : ℝ) (hM : 0 < M) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1,
      M * (eta (sharpG t) sharpD)^a < cost (sharpPair t) := by
  obtain ⟨c,hc,hlo⟩ := sharp_lower
  let b := 2*a-1
  have hb : 0 < b := by unfold b; linarith
  let z := c/(2*M)
  have hz : 0 < z := by unfold z; positivity
  let t : ℝ := min 1 (z ^ b⁻¹)
  have ht : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos hz _)
  have hI : t ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith,min_le_left ..⟩
  have hpow : t^b ≤ z :=
    (Real.rpow_le_rpow ht.le (min_le_right ..) hb.le).trans_eq
      (Real.rpow_inv_rpow hz.le hb.ne')
  have he : (t^2)^a = t^b * t := by
    rw [←Real.rpow_natCast_mul ht.le 2 a]
    norm_num
    rw [show 2*a = b+1 by unfold b; ring,Real.rpow_add ht,Real.rpow_one]
  refine ⟨t,hI,?_⟩
  have hl := hlo t hI
  rw [abs_of_pos ht] at hl
  have hmc : M*t^b < c := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*M)).mp hpow
    linarith
  calc
    _ ≤ M*(t^2)^a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (eta_nonneg ..) (sharp_eta t) (by linarith)) hM.le
    _ = M*t^b*t := by rw [he,mul_assoc]
    _ < c*t := mul_lt_mul_of_pos_right hmc ht
    _ ≤ _ := hl

theorem sharp_compact :
    ∃ K : Set Ordinary, IsCompact K ∧
      (∀ u ∈ K, Head 20 (fromVec 20 u.1) ∧ Head 12 (fromVec 12 u.2) ∧ (raw u).1 4 = 1) ∧
      ∀ a : ℝ, 1/2 < a → ∀ M : ℝ, 0 < M → ∃ u ∈ K,
        M * (eta (fromVec 20 u.1) (fromVec 12 u.2))^a < cost u := by
  refine ⟨sharpPair '' Set.Icc (-1:ℝ) 1,isCompact_Icc.image sharp_continuous,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    obtain ⟨hg,hd⟩ := sharp_heads t
    rw [sharp_raw]
    simp only [sharpPair,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le]
    exact ⟨hg,hd,rfl⟩
  intro a ha M hM
  obtain ⟨t,ht,he⟩ := sharp_exponent a ha M hM
  obtain ⟨hg,hd⟩ := sharp_heads t
  refine ⟨sharpPair t,mem_image_of_mem _ ht,?_⟩
  simpa only [sharpPair,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le] using he

#print axioms sharp_compact
#print axioms exterior
#print axioms loss
#print axioms eta
#print axioms loss_nonneg
#print axioms loss_min
#print axioms eta_nonneg
#print axioms exterior_zero
#print axioms loss_zero
#print axioms eta_zero
#print axioms sharpPrefix
#print axioms sharpData
#print axioms sharpD
#print axioms sharpG
#print axioms sharpPair
#print axioms sharp_polynomials
#print axioms sharp_heads
#print axioms sharp_recover
#print axioms sharp_raw
#print axioms sharp_observe
#print axioms sharp_regular
#print axioms sharp_continuous
#print axioms eucl_axis
#print axioms sharp_eta
#print axioms sharp_lower
#print axioms sharp_exponent
end
end MultiplicationBudget.RegularB
