import Ch4.RegularLower

/-! The nearest rank-one correction at a regular B prefix may have zero
first column. Its approximation is made by varying only the first output
and keeping both the actual four-product prefix and the twelve fixed. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Topology Filter Polynomial
noncomputable section

def regular (u : Ordinary) :=
  Head 20 (fromVec 20 u.1) ∧ Head 12 (fromVec 12 u.2) ∧
    HeadOK (fromVec 20 u.1) (fromVec 12 u.2) ∧ (raw u).1 4 ≠ 0

def fixed (u : Ordinary) : Set Ordinary :=
  {v | ∃ G D : ℝ[X], v = (vec 20 G,vec 12 D) ∧ v.2 = u.2 ∧
    G.natDegree ≤ 20 ∧ D.natDegree ≤ 12 ∧
    let W := V (raw u).1
    Grow 4 W ∧ ∃ f ∈ W, ∃ g ∈ W, G ∈ addRow W (f*g) ∧ D ∈ addRow W (f*g)}

def fixedCost (u : Ordinary) := infDist (encode u) (encode '' fixed u)

def finish (z : Data) := vec 20 (completed z)

def update (u : Ordinary) (r : Coordinates) : Ordinary :=
  (u.1 - finish (raw u) + finish (restore (raw u) r), u.2)

theorem reg_good {u : Ordinary} (hu : regular u) : good u :=
  ⟨⟨hu.1.top.trans_ne one_ne_zero,hu.2.1.top.trans_ne one_ne_zero⟩,hu.2.2.2⟩

theorem fixed_subset (u : Ordinary) : fixed u ⊆ actual := by
  rintro _ ⟨G,D,rfl,_,eg,ed,h₄,f,hf,g,hg,hG,hD⟩
  exact ⟨G,D,⟨_,h₄.step hf hg,hG,hD⟩,eg,ed,rfl⟩

theorem fixed_nonempty {u : Ordinary} (hu : regular u) : (fixed u).Nonempty := by
  have hfit : Fits (raw u) (fromVec 20 u.1) (fromVec 12 u.2) := by
    rw [raw,normal_fixed hu.1,normal_fixed hu.2.1]
    exact recover_fits hu.1 hu.2.1 hu.2.2.1
  let W := V (raw u).1
  have hd : fromVec 12 u.2 ∈ W := by
    simpa using W.add_mem (U_le_V _ hfit.2) (T_mem _)
  refine ⟨_,0,fromVec 12 u.2,rfl,?_,by simp,hu.2.1.degree.le,V_grow _ hu.2.2.2,
    0,W.zero_mem,0,W.zero_mem,Submodule.zero_mem _,oldRow hd⟩
  exact funext (fun i => fromVec_get 12 _ i)

theorem update_read {u : Ordinary} (hu : good u) : update u (observe u) = u := by
  simp [update,observe,restore_id hu.2]

theorem smooth_finish (z : Data) : ContDiffAt ℝ 1 finish z := by
  have hp : ContDiffAt ℝ 1 (fun p : Data => p.1) z := contDiffAt_fst
  have hm : ContDiffAt ℝ 1 (fun p : Data => arrange p.2 0) z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [arrange] <;> fun_prop
  have hs : MeanPair.Smooth z (fun p : Data => completed p) := by
    have he (q : Data) : writeRows q.1 q.2 = emit q.1 (arrange q.2 0) := by
      simp [emit_arrange,writeAux]
    simp only [completed,he]
    apply ((PairBSmooth.smooth_T hp).mul (PairBSmooth.smooth_H hp)).add
    intro i
    simp only [emit,finsetSum_coeff]
    exact ContDiffAt.sum (fun j _ =>
      ((PairBSmooth.smooth_col hp j).cmul (contDiffAt_pi.mp hm j)) i)
  exact contDiffAt_pi.mpr fun i => hs i.val

theorem smooth_update (s : Ordinary × Coordinates) (hs : good s.1) :
    ContDiffAt ℝ 1 (fun v : Ordinary × Coordinates => update v.1 v.2) s := by
  have hr : ContDiffAt ℝ 1 (fun v : Ordinary × Coordinates => raw v.1) s :=
    (smooth_raw hs.1).comp s contDiffAt_fst
  have hw : ContDiffAt ℝ 1 (fun v : Ordinary × Coordinates => restore (raw v.1) v.2) s :=
    ContDiffAt.fun_comp (g:=fun t : Data × Coordinates => restore t.1 t.2)
      (f:=fun v : Ordinary × Coordinates => (raw v.1,v.2)) s
      (smooth_restore _ hs.2) (hr.prodMk contDiffAt_snd)
  exact ((contDiffAt_fst.fst.sub ((smooth_finish _).comp s hr)).add
    ((smooth_finish _).comp s hw)).prodMk contDiffAt_fst.snd

theorem physical_witness {z : Data} {G D : ℝ[X]} (hf : Fits z G D) (he : z ∈ realized) :
    Grow 4 (V z.1) ∧ ∃ f ∈ V z.1, ∃ g ∈ V z.1,
      G ∈ addRow (V z.1) (f*g) ∧ D ∈ addRow (V z.1) (f*g) := by
  obtain ⟨hn,b,k,hk⟩ := he
  let f := left z.1 (readInput z b k)
  let g := right z.1 b (z.2.1 0) (z.2.1 1)
  have hr := recorded z.1 (readInput z b k) b (z.2.1 0) (z.2.1 1)
  rw [record_id hk] at hr
  have hrow : G - f*g ∈ V z.1 := by simpa [f,g] using (V z.1).sub_mem hf.1 hr
  refine ⟨V_grow _ hn,f,left_mem _ _,g,U_le_V _ (right_mem _ _ _ _),?_,?_⟩
  · simpa using (addRow (V z.1) (f*g)).add_mem (oldRow hrow) (newRow _ _)
  exact oldRow (by simpa using (V z.1).add_mem (U_le_V _ hf.2) (T_mem _))

#print axioms physical_witness

theorem update_mem {u : Ordinary} (hu : regular u) (r : Coordinates)
    (he : restore (raw u) r ∈ realized) : update u r ∈ fixed u := by
  have hf : Fits (raw u) (fromVec 20 u.1) (fromVec 12 u.2) := by
    rw [raw,normal_fixed hu.1,normal_fixed hu.2.1]
    exact recover_fits hu.1 hu.2.1 hu.2.2.1
  obtain ⟨v,hv⟩ := aux_exists hf.1
  let z := restore (raw u) r
  let G := primary z v
  have hp : z.1 = (raw u).1 := rfl
  have hG : G = completed z + (fromVec 20 u.1 - completed (raw u)) := by
    unfold G primary
    rw [hp,hv]
  have hi : update u r = (vec 20 G,vec 12 (fromVec 12 u.2)) := by
    refine Prod.ext ?_ (funext fun i => (fromVec_get 12 _ i).symm)
    funext i
    change u.1 i - (completed (raw u)).coeff i + (completed z).coeff i = G.coeff i
    rw [hG,coeff_add,coeff_sub,fromVec_get,add_comm]
  have hf' : Fits z G (fromVec 12 u.2) := by
    constructor
    · rw [hG,add_sub_cancel_left,hp]; exact hf.1
    rw [hp]; exact hf.2
  have hw := physical_witness hf' he
  rw [hp] at hw
  exact ⟨G,fromVec 12 u.2,hi,rfl,(primary_head z v).degree.le,hu.2.1.degree.le,hw⟩

theorem continuous_update {u : Ordinary} (hu : good u) : Continuous (update u) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have h := (smooth_update (u,r) hu).continuousAt
  have hi : ContinuousAt (fun q : Coordinates => (u,q)) r :=
    continuousAt_const.prodMk continuousAt_id
  exact h.comp hi

#print axioms continuous_update

theorem rank_fixed {u : Ordinary} (hu : regular u) {r : Coordinates} (hr : RankOne r) :
    update u r ∈ closure (fixed u) := by
  rcases r with ⟨t,v,w⟩
  change t = 0 ∧ parallel v w at hr
  obtain ⟨rfl,hp⟩ := hr
  by_cases hv : v = 0
  · subst v
    let F : ℝ → Ordinary := fun a => update u (0,a • w,w)
    have hc : ContinuousAt F 0 := by
      have hf : Continuous (fun a : ℝ => ((0,a • w,w) : Coordinates)) := by fun_prop
      exact ((continuous_update (reg_good hu)).comp hf).continuousAt
    have h0 : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by rw [closure_compl_singleton]; trivial
    have hm : F '' ({0}ᶜ : Set ℝ) ⊆ fixed u := by
      rintro _ ⟨a,ha,rfl⟩
      have hh : a ≠ 0 := ha
      exact update_mem hu (0,a • w,w) (restore_exact (z:=raw u) hu.2.2.2 (k:=a⁻¹) (inv_smul_smul₀ hh w).symm)
    simpa only [F,zero_smul] using closure_mono hm (mem_closure_image hc h0)
  obtain ⟨k,hk⟩ := hp.factor hv
  exact subset_closure (update_mem hu (0,v,w) (restore_exact (z:=raw u) hu.2.2.2 hk))

theorem cost_le_fixed {u : Ordinary} (hu : regular u) : cost u ≤ fixedCost u :=
  infDist_le_infDist_of_subset (Set.image_mono (fixed_subset u)) ((fixed_nonempty hu).image encode)

#print axioms regular
#print axioms fixed
#print axioms fixedCost
#print axioms finish
#print axioms update
#print axioms reg_good
#print axioms fixed_subset
#print axioms fixed_nonempty
#print axioms update_read
#print axioms smooth_finish
#print axioms smooth_update
#print axioms update_mem
#print axioms rank_fixed
#print axioms cost_le_fixed
end
end MultiplicationBudget.RegularB
