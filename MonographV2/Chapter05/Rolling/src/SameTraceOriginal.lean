module
public import RollingFourier.InterleavedRolling
public import TraceOriginalH
public import ExactOriginalCharge
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget WeightedSinc DiscreteFourier ActivationPartition CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def actualSampling (g:ℕ) (d:ℕ→ℕ) (pos:ℕ→ℕ→Finset ℕ) : Finset ℕ :=
 (Icc 1 g).biUnion (fun p=>(Icc 1 (prepLevels d p)).biUnion (pos p))

private lemma prepLevels_le (d:ℕ→ℕ) (p:ℕ) : prepLevels d p ≤ d p+1 := by
 unfold prepLevels; split_ifs <;> omega

private lemma padded_sampling_eq (d:ℕ→ℕ) (pos:ℕ→ℕ→Finset ℕ) (p:ℕ) :
 ((Icc 1 (d p+1)).biUnion (fun j=>if j≤prepLevels d p then pos p j else ∅)) =
 (Icc 1 (prepLevels d p)).biUnion (pos p) := by
 classical
 ext u
 simp only [mem_biUnion,mem_Icc]
 constructor
 · rintro ⟨j,hj,hu⟩
   split_ifs at hu with h
   · exact ⟨j,⟨hj.1,h⟩,hu⟩
   · simp at hu
 · rintro ⟨j,hj,hu⟩
   exact ⟨j,⟨hj.1,hj.2.trans (prepLevels_le d p)⟩,by simpa [hj.2] using hu⟩

/-- All five numerical conclusions for the SAME actual retained law and the
SAME sampling-position trace. The assumptions are the already-constructed
trace invariants; this result itself is not the general dynamic-source
construction. Z is the exact largest deficient scale, or one. -/
theorem same_trace_original_one
    {G : ℕ→Finset ℕ} {d : ℕ→ℕ} {g:ℕ} {M:Law}
    (r:RetainedLevel M)
    (trace:PreparationTrace (originalMixtures G) d g r.out)
    (L:ℕ→ℝ) (n K R:ℝ) (D:ℕ)
    (B:ℕ→Prop) (pos:ℕ→ℕ→Finset ℕ) (c:ℕ→ℝ)
    (hg:1≤g) (hn:256≤n) (hK:1≤K) (hk_eq:K=n/logTwo n)
    (hD:D=⌈128*K⌉₊+1) (hL1:L 1≤n)
    (hL:∀ p∈Icc 1 g,(2:ℝ)^(2^22:ℕ)≤L p)
    (hscale:∀ p,1≤p→p<g→(3/2:ℝ)*L (p+1)≤L p)
    (hd:∀ p∈Icc 1 g,d p=canonD (L p))
    (hdisj:(↑(indices g):Set ℕ).PairwiseDisjoint G)
    (hP:n/2 ≤ ((sourceUnionOne g G).card:ℝ))
    (hpos:∀ z∈sourceUnionOne g G,0<z)
    (hsize:∀ i∈indices g,L i*K/2 ≤ ((G i).card:ℝ) ∧ ((G i).card:ℝ)≤2*L i*K)
    (hG:∀ i∈indices g,0<(G i).card)
    (Rrow:Fin (trace.taggedRows (2^15)).length→ℝ)
    (hR:0≤R) (hRnn:∀ i,0≤Rrow i)
    (hRsum:(∑ i,Rrow i)/K^2≤R)
    (heps:∀ idx:Fin (trace.taggedRows (2^15)).length,
      let tr := (trace.taggedRows (2^15))[idx.val]
      let w := canonWold K L d tr.prep tr.level
      tr.data.eps ≤102400*((tr.level:ℝ)^2*K/
        (thetaLevel K (L tr.prep) w tr.level*L tr.prep*w))*(Rrow idx/K^2)+
        386*(1/(L tr.prep)^2+n^(-1/10:ℝ)))
    (hrel:∀ tr∈trace.taggedRows (2^15),tr.data.rel=n^(-1/5:ℝ))
    (herr:∀ tr∈trace.taggedRows (2^15),tr.data.err≤2*n^(-12:ℝ))
    (hsmall:∀ U:Finset ℤ,U.card<D→setMass r.out.w r.out.x U≤
      16*((U.card:ℝ)+(canonB0 K (L g):ℝ))/(poolSize K (L g) (prepLevels d g):ℝ))
    (hpair:∀ z:ℤ,OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z≤
      2*(1.01:ℝ)^(prepLevels d g)/(L g*K))
    (hS:∀ p∈Icc 1 g,∀ j∈Icc 1 (prepLevels d p),(pos p j).card≤poolSize K (L p) j)
    (hc:∀ i,0≤c i)
    (hnear:∀ p∈Icc 1 g,¬B p→∀ j∈Icc 1 (prepLevels d p),∀ i∈pos p j,
       2-thetaLevel K (L p) (canonWold K L d p j) j≤c i/K) :
    let η:=canonCExp*(1/(Real.log (L g)/Real.log 2)^3+
      (Real.log (L g)/Real.log 2)/L g+
      L 1*(Real.log (L 1)/Real.log 2)*n^(-1/10:ℝ))
    (∀ a:ℤ,OriginalOuter.atom (sampleWeight r.out.w (2^16)) (samples r.out.x (2^16)) a ≤
        (2:ℝ)^(η*(R+1))*((2:ℝ)^62*(logTwo n/(sourceUnionOne g G).card)*
        (2:ℝ)^(-target (sourceUnionOne g G) (logTwo n))+n^(-8:ℝ))) ∧
    (∀ U:Finset ℤ,(U.card:ℝ)≤128*K→setMass r.out.w r.out.x U≤(1:ℝ)/1000) ∧
    (∀ z:ℤ,OriginalOuter.atom (r.out.combine r.out).w (r.out.combine r.out).x z≤1/(K*(L g)^(9/10:ℝ))) ∧
    samplingCharge (actualSampling g d pos) c K ≤ absCJ*(1+(originalDefScale g L B)^(1/20:ℝ)) ∧
    ∀ p∈Icc 1 g,(((Icc 1 (prepLevels d p)).biUnion (pos p)).card:ℝ)≤644*K*(L p)^(1/20:ℝ) := by
  classical
  have hLg : g∈Icc 1 g:=mem_Icc.2 ⟨hg,le_rfl⟩
  have h100 : ∀ p∈Icc 1 g,(2:ℝ)^100≤L p := fun p hp=>
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 100≤2^22)).trans (hL p hp)
  have h20 : ∀ p∈Icc 1 g,(2:ℝ)^20≤L p:=fun p hp=>
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 20≤100)).trans (h100 p hp)
  have hbase : ∀ p∈Icc 1 g,2≤L p:=fun p hp=> (by norm_num : (2:ℝ)≤2^100).trans (h100 p hp)
  have hds : ∀ p∈Icc 1 g,(d p:ℝ)≤3*(Real.log (L p)/Real.log 2) :=
    fun p hp=>by rw [hd p hp]; exact (canonD_specs (L p) (h100 p hp)).2.2.2
  have hjub : prepLevels d g ≤ canonD (L g)+1 := (prepLevels_le _ _).trans (by rw [hd g hLg])
  have hj1 : 1≤prepLevels d g := by
    unfold prepLevels; split_ifs <;> have := (canonD_specs (L g) (h100 g hLg)).1 <;> rw [←hd g hLg] at this <;> omega
  have hW : (2:ℝ)^22*K≤(poolSize K (L g) (prepLevels d g):ℝ) := by
    have h1:=asymp_L_pool (L g) (prepLevels d g) (hL g hLg) hj1
      ((Nat.cast_le.mpr hjub).trans (canonD_merge_log (L g) (h100 g hLg)))
    have h2:=poolSize_ge K (L g) (prepLevels d g)
    have h3 : (2:ℝ)^22≤(2:ℝ)^28 := by norm_num
    calc _≤K*(2:ℝ)^28 := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right h3 (by linarith)
         _≤ _ := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans h2
  let S:=fun p j=>if j≤prepLevels d p then pos p j else ∅
  have hS' : ∀ p∈Icc 1 g,∀ j∈Icc 1 (d p+1),(S p j).card≤poolSize K (L p) j := by
    intro p hp j hj
    dsimp [S]
    split_ifs with h
    · exact hS p hp j (mem_Icc.2 ⟨(mem_Icc.1 hj).1,h⟩)
    · simp
  have hn' : ∀ p∈Icc 1 g,¬B p→∀ j∈Icc 1 (d p+1),∀ i∈S p j,
      2-thetaLevel K (L p) (canonWold K L d p j) j≤c i/K := by
    intro p hp hB j hj i hi
    dsimp [S] at hi
    split_ifs at hi with h
    · exact hnear p hp hB j (mem_Icc.2 ⟨(mem_Icc.1 hj).1,h⟩) i hi
    · simp at hi
  refine ⟨?_, actual_final_small_001 r K (L g) _ D hK (by linarith [hbase g hLg]) hW hD hsmall,
     actual_final_pair_09 r K (L g) _ (by linarith) (h100 g hLg) hjub hpair, ?_, ?_⟩
  · apply trace_original_H trace L n K R hg hn hK hdisj hP hpos h20 hscale _ _ _ hG hL1 hds Rrow hR hRnn hRsum heps hrel herr
    · simpa [←hk_eq] using hsize
    · intro i hi
      rw [hd i hi]
      exact (canonD_specs (L i) (h100 i hi)).2.1
    · intro i hi
      rw [hd i hi]
      exact (canonD_specs (L i) (h100 i hi)).2.2.1
  · have hJ := actual_charge_original_Z K g L d B S c hK hbase hscale hds
      (canonWold_ge_half K g L d hK hL hscale hd) hS' hc hn'
    have heq : ((Icc 1 g).biUnion (fun p=>(Icc 1 (d p+1)).biUnion (S p)))=actualSampling g d pos := by
      unfold actualSampling S
      simp_rw [padded_sampling_eq]
    rwa [heq] at hJ
  · intro p hp
    have h := actual_preparation_count K (L p) (d p) (S p) hK (by linarith [hbase p hp]) (hds p hp) (hS' p hp)
    simpa [S,padded_sampling_eq] using h
#print axioms same_trace_original_one
end
end MultiplicationBudget.RollingFourier
