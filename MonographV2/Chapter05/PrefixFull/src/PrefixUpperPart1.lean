import PrefixWordCore
import PrefixProjectorDimension
import PrefixFamilyModel
import Witness6Cert
import Witness7Cert
import Witness8Cert


/- exact pending component PrefixBasisMap.lean source SHA256 1877e9ca56c5c518457b38f906c969bf199ee4d94f106285d283f0f447bd4ff8; only import declarations consolidated. -/
open Polynomial Set MF25.DoubleOrbit.Chart
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section
variable {r h : ℕ}
theorem poly_rows (e : Term (r+1)) : IsPolyRows (poly e) := by
  induction e with
  | lit a => exact isPolyRows_const _
  | x => exact isPolyRows_const _
  | param i => exact isPolyRows_C ((PMap.proj i).scalar)
  | add a b ha hb => exact isPolyRows_add ha hb
  | mul a b ha hb => exact isPolyRows_mul ha hb
  | pow a k ha =>
    change IsPolyRows (fun z=>poly a z ^ k)
    induction k with
    | zero => simpa only [pow_zero] using (isPolyRows_const (E:=E r) (1:ℝ[X]))
    | succ j ih => simpa only [pow_succ] using isPolyRows_mul ih ha
def pad (u : Fin h→ℝ) : E r := fun i=>if hi:i.val<h then u ⟨i.val,hi⟩ else 0
theorem pad_poly : PMap (pad (h:=h) (r:=r)) := by
  apply pmap_real_pi;intro i;unfold pad
  split
  · exact (PMap.proj _).scalar
  · exact IsPoly.const _
def rawBasis (terms : Fin 6→Term (r+1)) (u : Fin h→ℝ) : Mat 13 6 :=
  fun i j=>(poly (terms j) (pad u)).coeff i.val
theorem rawBasis_poly (ts : Fin 6→Term (r+1)) : PMap (rawBasis (h:=h) ts) := by
  apply pmap_pi;intro i;apply pmap_real_pi;intro j
  exact (poly_rows (ts j) i.val).comp pad_poly
theorem family_dimension (ts : Fin 6→Term (r+1)) :
    Semi (fun P=>P∈projectFamily (rawBasis (h:=h) ts)) ∧
    dimension (projectFamily (rawBasis (h:=h) ts))≤h := graph_dimension (rawBasis_poly ts)
#print axioms family_dimension
end
end MF25.PrefixFreedom


/- exact pending component PrefixUpperGlue.lean source SHA256 8d32c0b9b1b1d762d4593a64f449e13687074cd3fad3443a7545b51f479055bb; only import declarations consolidated. -/
open Polynomial Matrix Set Filter Topology MF25.DoubleOrbit.Chart
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section
variable {r h k : ℕ}

def basis17 (ts : Fin 6 → Term (r+1)) (u : Fin h → ℝ) : Mat 17 6 :=
  fun i j => (poly (ts j) (pad u)).coeff i.val

theorem basis17_poly (ts : Fin 6 → Term (r+1)) : PMap (basis17 (h:=h) ts) := by
  apply pmap_pi
  intro i
  apply pmap_real_pi
  intro j
  exact (poly_rows (ts j) i.val).comp pad_poly

def spanPolys (q : Fin k → ℝ[X]) : Space ℝ := Submodule.span ℝ (range q)

theorem spanPolys_cap (q : Fin k → ℝ[X]) (hc : ∀ j, (q j).natDegree ≤ 16)
    {p : ℝ[X]} (hp : p ∈ spanPolys q) : p.natDegree ≤ 16 := by
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  rw [←hc']
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_smul_le ..).trans (hc j)

theorem spanPolys_coords (q : Fin k → ℝ[X]) (hc : ∀ j, (q j).natDegree ≤ 16)
    (P : Mat 17 17) (hr : Represents (fun i j => (q j).coeff i.val) P) :
    CutRep (spanPolys q) P := by
  let B : Mat 17 k := fun i j => (q j).coeff i.val
  obtain ⟨_,hPB,Q,hP⟩ := hr
  change P*B=B at hPB
  change P=B*Q at hP
  have hsum (c : Fin k→ℝ) : coords17 (∑ j, c j • q j) = B *ᵥ c := by
    funext i
    change (∑ j, c j • q j).coeff i.val = ∑ j, (q j).coeff i.val * c j
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,mul_comm]
  intro p
  constructor
  · intro hp
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    refine ⟨spanPolys_cap q hc hp, B *ᵥ c, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPB, ←hsum, hc']
  · rintro ⟨hd,v,hv⟩
    let c := Q *ᵥ v
    let t := ∑ j, c j • q j
    have htmem : t ∈ spanPolys q :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,rfl⟩
    have ht : t.natDegree ≤ 16 := spanPolys_cap q hc htmem
    have hct : coords17 t = coords17 p := by
      rw [←hv, Matrix.mulVecLin_apply, hP]
      change coords17 (∑ j, c j • q j) = (B*Q) *ᵥ v
      simp only [hsum,c,Matrix.mulVec_mulVec]
    have he : t=p := by
      ext i
      by_cases hi : i<17
      · exact congrFun hct ⟨i,hi⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : t.natDegree < i),coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    rwa [he] at htmem

def prefixHull (a b c d : ℝ[X]) : Space ℝ :=
  adjoin (adjoin (adjoin (adjoin (inputs ℝ) a) b) c) d

theorem prefixHull_span (a b c d : ℝ[X]) :
    prefixHull a b c d = spanPolys (![1,X,a,b,c,d] : Fin 6 → ℝ[X]) := by
  have he : range (![1,X,a,b,c,d] : Fin 6 → ℝ[X]) = {d,c,b,a,(1:ℝ[X]),X} := by
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨5,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [spanPolys,he]
  simp only [prefixHull,adjoin,inputs,Submodule.span_insert]
  simp only [sup_left_comm,sup_comm]

theorem familyHistory_extend {A : Set CutMat} {b n k : ℕ} {V : Space ℝ} {p : ℝ[X]}
    (C : Capped b V k p) (H : FamilyHistory A b n V) (hn : 4≤n)
    (hc : n=4 → ∃ P∈A, CutRep V P) :
    ∃ W : Space ℝ, FamilyHistory A b (n+k) W ∧ p∈W := by
  induction C generalizing n with
  | finish hp => exact ⟨_,by simpa using H,hp⟩
  | @gate V k p f g hf hg hb C ih =>
    have H' : FamilyHistory A b (n+1) (adjoin V (f*g)) := .step H hf hg hb hc
    obtain ⟨W,hW,hw⟩ := ih H' (by omega) (fun he => (by omega : False).elim)
    exact ⟨W,by simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hW,hw⟩

theorem coefficient_open_exact {A : Set CutMat} {m r : ℕ} {f : E r → ℝ[X]}
    (hopen : (fun z => coords (r+1) (f z)) '' univ ∈ 𝓝 (coords (r+1) (f 0)))
    (hcap : ∀ z, (f z).natDegree≤r)
    (hpath : ∀ z, ∃ W : Space ℝ, FamilyHistory A r m W ∧ f z∈W) :
    (interior (familyOutputs A m r)).Nonempty := by
  let U := interior ((fun z => coords (r+1) (f z)) '' univ)
  have hU : U.Nonempty := ⟨coords (r+1) (f 0), mem_interior_iff_mem_nhds.mpr hopen⟩
  have hUnz : ∃ y∈U, y (Fin.last r)≠0 := by
    obtain ⟨y,hy⟩ := hU
    by_cases hz : y (Fin.last r)=0
    · let g : ℝ→E r := fun t => y + t • (Pi.single (Fin.last r) 1 : E r)
      have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
      have hopen' : IsOpen (g ⁻¹' U) := isOpen_interior.preimage hg
      have hn : (g ⁻¹' U).Nonempty := ⟨0, by simpa [g] using hy⟩
      obtain ⟨t,ht,ht0⟩ := (dense_iff_inter_open.mp (dense_compl_singleton (0:ℝ))) _ hopen' hn
      refine ⟨g t,ht,?_⟩
      have hnz : t≠0 := ht0
      simpa [g,Pi.add_apply,Pi.smul_apply,hz,smul_eq_mul] using hnz
    · exact ⟨y,hy,hz⟩
  obtain ⟨y,hy,hi⟩ := hUnz
  let V := U ∩ {y : E r | y (Fin.last r) ≠ 0}
  have hVopen : IsOpen V := isOpen_interior.inter (isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const)
  have hyV : y∈V := ⟨hy,hi⟩
  have hVsub : V ⊆ familyOutputs A m r := by
    rintro v ⟨hv,hv'⟩
    obtain ⟨z,_,rfl⟩ := interior_subset hv
    obtain ⟨W,hW,hw⟩ := hpath z
    refine ⟨m,le_rfl,r,W,f z,hW,hw,natDegree_eq_of_le_of_coeff_ne_zero (hcap z) ?_,rfl⟩
    exact hv'
  exact ⟨y,interior_maximal hVsub hVopen hyV⟩

/-- Actual semialgebraic family of realizable four-gate spaces with a real open exact-degree image. -/
def UpperFamily (m r h : ℕ) : Prop :=
  ∃ A : Set CutMat, Semi (fun P => P∈A) ∧ dimension A≤h ∧
    (∀ P∈A, ∃ V : Space ℝ, FamilyHistory A r 4 V ∧ CutRep V P) ∧
    (interior (familyOutputs A m r)).Nonempty

theorem upper_family_from_witness (ts : Fin 6 → Term (r+1))
    (W : E r→Space ℝ) (f : E r→ℝ[X])
    (hhr : h≤r+1)
    (hspan : ∀ z, W z = spanPolys (fun j => poly (ts j) z))
    (hdegree : ∀ z j, (poly (ts j) z).natDegree≤16)
    (hdep : ∀ z z', (∀ i : Fin (r+1), i.val<h→z i=z' i)→W z=W z')
    (hpre : ∀ (A : Set CutMat) z, FamilyHistory A r 4 (W z))
    (hsuf : ∀ z, Capped r (W z) k (f z))
    (hcap : ∀ z, (f z).natDegree≤r)
    (hopen : (fun z => coords (r+1) (f z)) '' univ ∈ 𝓝 (coords (r+1) (f 0))) :
    UpperFamily (4+k) r h := by
  let A := projectFamily (basis17 (h:=h) ts)
  obtain ⟨ha,hdim⟩ := graph_dimension (basis17_poly (h:=h) ts)
  have hrep (u : Fin h→ℝ) (P : CutMat) (hp : Represents (basis17 ts u) P) :
      CutRep (W (pad u)) P := by
    rw [hspan]
    exact spanPolys_coords _ (hdegree (pad u)) P hp
  have hevery (P : CutMat) (hp : P∈A) :
      ∃ V : Space ℝ, FamilyHistory A r 4 V ∧ CutRep V P := by
    obtain ⟨⟨u,P'⟩,hP,e⟩ := hp
    change P'=P at e
    subst P'
    exact ⟨W (pad u),hpre A (pad u),hrep u P hP⟩
  have hcut (z : E r) : ∃ P∈A, CutRep (W z) P := by
    let u : Fin h→ℝ := fun i => z ⟨i.val,i.isLt.trans_le hhr⟩
    obtain ⟨P,hP⟩ := represents_exists (basis17 ts u)
    refine ⟨P, ⟨(u,P),hP,rfl⟩,?_⟩
    rw [hdep z (pad u) (by intro i hi; simp [pad,hi,u])]
    exact hrep u P hP
  refine ⟨A,ha,hdim,hevery,coefficient_open_exact hopen hcap ?_⟩
  intro z
  exact familyHistory_extend (hsuf z) (hpre A z) le_rfl (fun _ => hcut z)
#print axioms upper_family_from_witness
end
end MF25.PrefixFreedom


/- exact pending component PrefixUpperWitness6.lean source SHA256 d2545d7fcb2d2a7b4eb117be03ca613c60a12ddf4f2477fbb365690514d5eb25; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness6
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 32 4 (W4 z) := by
  have M0_0 : poly TOne z ∈ W0 z := by
    change (1:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have M0_1 : poly TX z ∈ W0 z := by
    change (X:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have ML1 : poly TL1 z ∈ W0 z := by
    unfold TL1
    exact zero_mem (z:=z) (V:=W0 z)

  have MR1 : poly TR1 z ∈ W0 z := by
    unfold TR1
    exact zero_mem (z:=z) (V:=W0 z)

  have FL1 : poly (TX+TL1) z ∈ W0 z := mem_add M0_1 ML1

  have FR1 : poly (TX+TR1) z ∈ W0 z := mem_add M0_1 MR1

  have M1_0 : poly TOne z ∈ W1 z := old_mem M0_0

  have M1_1 : poly TX z ∈ W1 z := old_mem M0_1

  have M1_2 : poly TG1 z ∈ W1 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W0 z) (poly TRaw1 z)

  have ML2 : poly TL2 z ∈ W1 z := by
    unfold TL2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 32) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 32) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 32) M2_1)) (mem_weighted ((57, some 3) : Key 32) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 32) M2_1)) (mem_weighted ((8, some 5) : Key 32) M2_2)

  have FL3 : poly (TG2+TL3) z ∈ W2 z := mem_add M2_4 ML3

  have FR3 : poly (TG2+TR3) z ∈ W2 z := mem_add M2_4 MR3

  have M3_0 : poly TOne z ∈ W3 z := old_mem M2_0

  have M3_1 : poly TX z ∈ W3 z := old_mem M2_1

  have M3_2 : poly TG1 z ∈ W3 z := old_mem M2_2

  have M3_4 : poly TG2 z ∈ W3 z := old_mem M2_4

  have M3_8 : poly TG3 z ∈ W3 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W2 z) (poly TRaw3 z)

  have ML4 : poly TL4 z ∈ W3 z := by
    unfold TL4
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((4, some 6) : Key 32) M3_1)) (mem_weighted ((28, some 7) : Key 32) M3_2)) (mem_weighted ((63, none) : Key 32) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((1, some 8) : Key 32) M3_1)) (mem_weighted ((114, none) : Key 32) M3_2)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_8 ML4

  have FR4 : poly (TG2+TR4) z ∈ W3 z := mem_add M3_4 MR4


  have H0 : FamilyHistory A 32 0 (W0 z) := .start
  have H1 : FamilyHistory A 32 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 32 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 32 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 32 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 6 32 9 := by
  exact upper_family_from_witness (h:=9) (k:=2) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness6


/- exact pending component PrefixUpperWitness7.lean source SHA256 e4276db0ed1153fd21afa8f52e36d35b525cc7cf4f16d8fa55ab2b3dbf0858eb; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness7
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 44 4 (W4 z) := by
  have M0_0 : poly TOne z ∈ W0 z := by
    change (1:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have M0_1 : poly TX z ∈ W0 z := by
    change (X:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have ML1 : poly TL1 z ∈ W0 z := by
    unfold TL1
    exact zero_mem (z:=z) (V:=W0 z)

  have MR1 : poly TR1 z ∈ W0 z := by
    unfold TR1
    exact zero_mem (z:=z) (V:=W0 z)

  have FL1 : poly (TX+TL1) z ∈ W0 z := mem_add M0_1 ML1

  have FR1 : poly (TX+TR1) z ∈ W0 z := mem_add M0_1 MR1

  have M1_0 : poly TOne z ∈ W1 z := old_mem M0_0

  have M1_1 : poly TX z ∈ W1 z := old_mem M0_1

  have M1_2 : poly TG1 z ∈ W1 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W0 z) (poly TRaw1 z)

  have ML2 : poly TL2 z ∈ W1 z := by
    unfold TL2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 44) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 44) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 44) M2_1)) (mem_weighted ((57, some 3) : Key 44) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 44) M2_1)) (mem_weighted ((8, some 5) : Key 44) M2_2)

  have FL3 : poly (TG2+TL3) z ∈ W2 z := mem_add M2_4 ML3

  have FR3 : poly (TG2+TR3) z ∈ W2 z := mem_add M2_4 MR3

  have M3_0 : poly TOne z ∈ W3 z := old_mem M2_0

  have M3_1 : poly TX z ∈ W3 z := old_mem M2_1

  have M3_2 : poly TG1 z ∈ W3 z := old_mem M2_2

  have M3_4 : poly TG2 z ∈ W3 z := old_mem M2_4

  have M3_8 : poly TG3 z ∈ W3 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W2 z) (poly TRaw3 z)

  have ML4 : poly TL4 z ∈ W3 z := by
    unfold TL4
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((4, some 6) : Key 44) M3_1)) (mem_weighted ((28, some 7) : Key 44) M3_2)) (mem_weighted ((63, none) : Key 44) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((1, some 8) : Key 44) M3_1)) (mem_weighted ((114, none) : Key 44) M3_2)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_8 ML4

  have FR4 : poly (TG2+TR4) z ∈ W3 z := mem_add M3_4 MR4


  have H0 : FamilyHistory A 44 0 (W0 z) := .start
  have H1 : FamilyHistory A 44 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 44 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 44 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 44 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 7 44 9 := by
  exact upper_family_from_witness (h:=9) (k:=3) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness7


/- exact pending component PrefixUpperWitness8.lean source SHA256 167f97cefb96835a6dc22610402a3d09a571769842b7f759e57709972b12aa0d; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness8
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 56 4 (W4 z) := by
  have M0_0 : poly TOne z ∈ W0 z := by
    change (1:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have M0_1 : poly TX z ∈ W0 z := by
    change (X:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have ML1 : poly TL1 z ∈ W0 z := by
    unfold TL1
    exact zero_mem (z:=z) (V:=W0 z)

  have MR1 : poly TR1 z ∈ W0 z := by
    unfold TR1
    exact zero_mem (z:=z) (V:=W0 z)

  have FL1 : poly (TX+TL1) z ∈ W0 z := mem_add M0_1 ML1

  have FR1 : poly (TX+TR1) z ∈ W0 z := mem_add M0_1 MR1

  have M1_0 : poly TOne z ∈ W1 z := old_mem M0_0

  have M1_1 : poly TX z ∈ W1 z := old_mem M0_1

  have M1_2 : poly TG1 z ∈ W1 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W0 z) (poly TRaw1 z)

  have ML2 : poly TL2 z ∈ W1 z := by
    unfold TL2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 56) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 56) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 56) M2_1)) (mem_weighted ((57, some 3) : Key 56) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 56) M2_1)

  have FL3 : poly (TG2+TL3) z ∈ W2 z := mem_add M2_4 ML3

  have FR3 : poly (TG1+TR3) z ∈ W2 z := mem_add M2_2 MR3

  have M3_0 : poly TOne z ∈ W3 z := old_mem M2_0

  have M3_1 : poly TX z ∈ W3 z := old_mem M2_1

  have M3_2 : poly TG1 z ∈ W3 z := old_mem M2_2

  have M3_4 : poly TG2 z ∈ W3 z := old_mem M2_4

  have M3_6 : poly TG3 z ∈ W3 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W2 z) (poly TRaw3 z)

  have ML4 : poly TL4 z ∈ W3 z := by
    unfold TL4
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((8, none) : Key 56) M3_1)) (mem_weighted ((4, none) : Key 56) M3_2)) (mem_weighted ((28, none) : Key 56) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact zero_mem (z:=z) (V:=W3 z)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_6 ML4

  have FR4 : poly (TX+TR4) z ∈ W3 z := mem_add M3_1 MR4


  have H0 : FamilyHistory A 56 0 (W0 z) := .start
  have H1 : FamilyHistory A 56 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 56 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 56 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 56 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 8 56 5 := by
  exact upper_family_from_witness (h:=5) (k:=4) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness8

