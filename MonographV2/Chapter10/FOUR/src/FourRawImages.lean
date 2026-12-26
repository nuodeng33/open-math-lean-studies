import FourRawCount
import ErrorConsumer
open Set Filter Topology MF01.General
open scoped Topology
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1500000

def signImage (b : Bool) : Set (Fin 17→ℝ) :=
  {v | ∃ z : RawWeights 4, rawMap 4 z=v ∧ (if b then 0<v 16 else v 16<0)}
def Bsign (b : Bool) := closure (signImage b)

theorem product_rawCore (x : GoodProduct) :
    let z := (fullProductHomeo.symm x.val).val
    ∃ hz : z∈rawOpen, rawCoreHomeo ⟨z,hz⟩=goodProductCoreHomeo x := by
  dsimp
  let zz := fullProductHomeo.symm x.val
  have hgood : chartGood (fullProductHomeo zz).2.2 := by rw [Homeomorph.apply_symm_apply]; exact x.property
  have hz : zz.val∈rawOpen := (rawOpen_in_domain zz).mpr hgood
  refine ⟨hz,?_⟩
  change goodProductCoreHomeo (rawGoodForward ⟨zz.val,hz⟩)=goodProductCoreHomeo x
  congr 1
  apply Subtype.ext
  exact fullProductHomeo.apply_symm_apply x.val

theorem rawChamber_lead (b : Signs) {z : RawWeights 4} (hz : z∈rawChamber b) :
    if b 0 then 0<(rawMap 4 z) 16 else (rawMap 4 z) 16<0 := by
  let h := rawOpen_fullDegree hz.1
  let q := fullProductHomeo ⟨z,h⟩
  have hh := hz.2
  change (rawCoreHomeo ⟨z,hz.1⟩).val∈chamber b at hh
  have h0 := hh.1 0
  change (if b 0 then 0<q.1.1.val else q.1.1.val<0) at h0
  rw [raw_to_product_output (⟨z,h⟩ : RawDomain),(outputEncode_top _).1]
  exact h0

def signedChoice (b : Bool) : ℝ := if b then 1 else -1
theorem signedChoice_sq (b : Bool) : signedChoice b^2=1 := by cases b <;> norm_num [signedChoice]
theorem signedChoice_ne (b : Bool) : signedChoice b≠0 := by cases b <;> norm_num [signedChoice]

def approxFive (b : Bool) (q : Five) (u : ℝ) : Five :=
  let σ := signedChoice b
  let d := σ*sqSign q.2.2.1
  (q.1+u,q.2.1+u,d*q.2.2.1+σ*u,d*q.2.2.2.1,d*q.2.2.2.2)

theorem approxFive_base (b : Bool) (q : Five) :
    chart (approxFive b q 0)=chart q := by
  rcases q with ⟨s,t,e,F,G⟩
  have hd : (signedChoice b*sqSign e)^2=1 := by rw [mul_pow,signedChoice_sq,sqSign_sq,one_mul]
  unfold approxFive chart
  simp only [add_zero,mul_zero]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · linear_combination -2*e*F*hd
  apply Prod.ext
  · linear_combination -2*e*G*hd
  · linear_combination (-2*s*t*e^2-2*F*G)*hd

theorem approxFive_cont (b : Bool) (q : Five) : Continuous (approxFive b q) := by
  unfold approxFive; fun_prop

theorem approxFive_e_sign (b : Bool) (q : Five) (u : ℝ) (hu : 0<u) :
    if b then 0<(approxFive b q u).2.2.1 else (approxFive b q u).2.2.1<0 := by
  have hs : sqSign q.2.2.1*q.2.2.1=|q.2.2.1| := by
    unfold sqSign
    split
    · rw [abs_of_nonneg ‹_›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]; ring
  have h : (approxFive b q u).2.2.1=signedChoice b*(|q.2.2.1|+u) := by
    unfold approxFive
    calc _ = signedChoice b*(sqSign q.2.2.1*q.2.2.1+u) := by ring
         _ = _ := by rw [hs]
  rw [h]
  cases b <;> simp [signedChoice] <;> linarith [abs_nonneg q.2.2.1]

theorem sum_nonzero_eventually (x : ℝ) : ∀ᶠ u : ℝ in 𝓝[>] 0, x+u≠0 := by
  by_cases hx : x=0
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u)] with u hu
    simpa [hx] using hu.ne'
  · exact mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ => x+u)).mem_nhds (by simpa using hx))

theorem approxFive_good (b : Bool) (q : Five) : ∀ᶠ u : ℝ in 𝓝[>] 0, chartGood (approxFive b q u) := by
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u),sum_nonzero_eventually q.1,
    sum_nonzero_eventually q.2.1] with u hu hs ht
  have h := approxFive_e_sign b q u hu
  refine ⟨?_,Or.inl (mul_ne_zero hs ht)⟩
  cases b <;> simp at h
  · exact h.ne
  · exact h.ne'

theorem product_anchor_in_chamber (b : Signs) (x : GoodProduct)
    (hl : if b 0 then 0<x.val.1.1.val else x.val.1.1.val<0)
    (he : if b 1 then 0<x.val.2.2.2.2.1 else x.val.2.2.2.2.1<0)
    (hs : ∀ i : Fin 8, if b ⟨i.val+2,by omega⟩ then 0<x.val.2.1.1.val i else x.val.2.1.1.val i<0) :
    (fullProductHomeo.symm x.val).val∈rawChamber b := by
  obtain ⟨hz,hzEq⟩ := product_rawCore x
  refine ⟨hz,?_⟩
  rw [hzEq]
  change productCore x∈chamber b
  refine ⟨fun i=>?_,mem_univ _,x.property.2⟩
  fin_cases i
  · exact hl
  · exact he
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hs 5
  · exact hs 6
  · exact hs 7

theorem signImage_subset_componentClosure (b : Signs) :
    signImage (b 0)⊆closure (rawMap 4 '' rawChamber b) := by
  rintro v ⟨z,rfl,hz⟩
  have hfull : z∈fullDegree 4 := by
    cases hb : b 0 <;> simp [hb] at hz
    · exact hz.ne
    · exact hz.ne'
  let q := fullProductHomeo ⟨z,hfull⟩
  obtain ⟨z0,hz0⟩ := rawChamber_nonempty b
  let q0 := fullProductHomeo ⟨z0,rawOpen_fullDegree hz0.1⟩
  have hl : if b 0 then 0<q.1.1.val else q.1.1.val<0 := by
    rw [raw_to_product_output (⟨z,hfull⟩ : RawDomain),(outputEncode_top _).1] at hz
    exact hz
  have hs : ∀ i : Fin 8, if b ⟨i.val+2,by omega⟩ then 0<q0.2.1.1.val i else q0.2.1.1.val i<0 := by
    intro i
    have hh := hz0.2.1 ⟨i.val+2,by omega⟩
    fin_cases i <;> exact hh
  let path (u : ℝ) : ProductChart := (q.1,q0.2.1,approxFive (b 1) q.2.2 u)
  let g (u : ℝ) := rawMap 4 (fullProductHomeo.symm (path u)).val
  have hc : Continuous path :=
    continuous_const.prodMk (continuous_const.prodMk (approxFive_cont _ _))
  have hgc : Continuous g := (continuous_rawMap 4).comp (continuous_subtypeVal.comp (fullProductHomeo.symm.continuous.comp hc))
  have hg0 : g 0=rawMap 4 z := by
    unfold g
    rw [raw_to_product_output,Homeomorph.apply_symm_apply,raw_to_product_output (⟨z,hfull⟩ : RawDomain)]
    have heq : productOut (path 0)=productOut q := by
      unfold productOut path
      simp only [approxFive_base]
    rw [heq]
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (rawMap 4 z)) := by
    rw [←hg0]
    exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ u : ℝ in 𝓝[>] 0, g u∈rawMap 4 '' rawChamber b := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u),approxFive_good (b 1) q.2.2] with u hu hg
    let w : GoodProduct := ⟨path u,hg⟩
    refine ⟨(fullProductHomeo.symm w.val).val,?_ ,rfl⟩
    apply product_anchor_in_chamber b w hl _ hs
    exact approxFive_e_sign (b 1) q.2.2 u hu
  exact mem_closure_of_tendsto ht ev

theorem chamber_output_closure (b : Signs) :
    closure (rawMap 4 '' rawChamber b)=Bsign (b 0) := by
  apply subset_antisymm
  · apply closure_mono
    rintro v ⟨z,hz,rfl⟩
    exact ⟨z,rfl,rawChamber_lead b hz⟩
  · exact closure_minimal (signImage_subset_componentClosure b) isClosed_closure

#print axioms chamber_output_closure
end
end MF01.FourBoundary
