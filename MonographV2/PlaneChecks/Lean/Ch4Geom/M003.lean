module
public import Ch4Geom.M002
public import DropUnion.MovingGramAnnihilator
public import Ch4Geom.M001
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import MatrixCertificates.Degree30Membership

-- Source BActualGuardedReturn
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Topology
noncomputable section

def bReturnBump (s : ℝ) := 4*s*(1-s)
def bReturnL (s : ℝ) : ℝ[X] := eplusPoly (1-2*s) (bReturnBump s) 0
def bReturnY (s : ℝ) : ℝ[X] := eplusPoly (2*s-1) (bReturnBump s) 0

theorem bReturn_K (s : ℝ) :
    K_drop seamExamplePrefix (bReturnL s)=![bReturnBump s,0,2*s-1] := by
  have hR : (H_drop seamExamplePrefix+bReturnL s)*L0_drop seamExamplePrefix-
      T_drop seamExamplePrefix = C (1-2*s)*X^8+C (bReturnBump s)*X^6 := by
    simp [seamExamplePrefix,H_drop,bReturnL,eplusPoly,L0_drop,T_drop,PrefixParams.delta,PrefixParams.eps,PrefixParams.g,Q_poly,S_poly]
    ring
  unfold K_drop
  rw [hR]
  ext i
  fin_cases i <;> rw [pi8653_apply] <;>
    simp only [H_drop,seamExamplePrefix,coeff_add,coeff_C_mul,coeff_X_pow] <;> norm_num

theorem bReturnGuards (s : ℝ) :
    seamExamplePrefix.D0_drop≠0 ∧ K_drop seamExamplePrefix (bReturnL s)≠0 ∧ bReturnY s≠0 := by
  refine ⟨by rw [seamExample_D0]; norm_num,?_,?_⟩
  · intro h
    rw [bReturn_K] at h
    have h1 := congrFun h 0
    have h2 := congrFun h 2
    simp at h1 h2
    have he : s=1/2 := by linarith only [h2]
    norm_num [bReturnBump,he] at h1
  · intro h
    have h1 := congrArg (fun p : ℝ[X]=>p.coeff 4) h
    have h2 := congrArg (fun p : ℝ[X]=>p.coeff 2) h
    simp only [bReturnY,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_zero] at h1 h2
    norm_num at h1 h2
    have he : s=1/2 := by linarith only [h1]
    norm_num [bReturnBump,he] at h2

/-- Detour in the original finite chart around BOTH codimension-three K=0
and codimension-four w=Y guards, keeping the actual prefix fixed. -/
def bGuardedReturnNorm (s : ℝ) : Fin 25→ℝ :=
  fun i=>match i.val with
  | 3=>1 | 10=>bReturnBump s | 11=>1-2*s | 13=>bReturnBump s
  | 14=>2*s-1 | 23=>1 | 24=>1-2*s | _=>0

theorem continuous_bGuardedReturnNorm : Continuous bGuardedReturnNorm := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [bGuardedReturnNorm,bReturnBump] <;> fun_prop

def bGuardedReturnProj (s : ℝ) : Mat33 := normProj25 .product20 (bGuardedReturnNorm s)

theorem bGuardedReturn_actual (s : ℝ) : bGuardedReturnProj s∈ActualSpacesB := by
  unfold bGuardedReturnProj
  rw [←orderedBOfNorm25_reparam (bGuardedReturnNorm s) 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

theorem bGuardedReturn_continuous : Continuous bGuardedReturnProj :=
  (continuous_normProj25 .product20).comp continuous_bGuardedReturnNorm

theorem bGuardedReturn_endpoints :
    bGuardedReturnProj 0=seamExampleProj (-1) ∧ bGuardedReturnProj 1=seamExampleProj 1 := by
  have h0 : bGuardedReturnNorm 0=seamExampleNorm (-1) := by
    funext i; fin_cases i <;> norm_num [bGuardedReturnNorm,bReturnBump,seamExampleNorm]
  have h1 : bGuardedReturnNorm 1=seamExampleNorm 1 := by
    funext i; fin_cases i <;> norm_num [bGuardedReturnNorm,bReturnBump,seamExampleNorm]
  constructor
  · rw [seamExampleProj_eq_norm _ (by norm_num),bGuardedReturnProj,h0]
  · rw [seamExampleProj_eq_norm _ (by norm_num),bGuardedReturnProj,h1]

theorem bReturn_M_actual (s : ℝ) :
    normPolyBasis25 .product20 (bGuardedReturnNorm s) 6 =
      M_B_poly seamExamplePrefix 0 (bReturnY s) (bReturnL s) := by
  simp [normPolyBasis25,bGuardedReturnNorm,M_B_poly,seamExamplePrefix,H_drop,T_drop,bReturnY,bReturnL,eplusPoly,Q_poly,S_poly,PrefixParams.g,PrefixParams.delta,PrefixParams.eps]
  ring

#print axioms bReturnGuards
#print axioms bGuardedReturn_endpoints
#print axioms bReturn_M_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.VectorProduct32
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

def vecPoly32 (x:E32) : ℝ[X] := ∑ i : Fin 33,C (x i)*X^i.val

lemma vecPoly32_coeff (x:E32) (i:Fin 33) : (vecPoly32 x).coeff i.val=x i := by
  unfold vecPoly32
  rw [coeff_sum_finset,Finset.sum_eq_single i]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hj
    simp [Polynomial.coeff_X_pow,show i.val≠j.val from fun h=>hj (Fin.ext h.symm)]
  · simp

lemma vecPoly32_cap (x:E32) : HasCap 32 (vecPoly32 x) := by
  intro k hk
  unfold vecPoly32
  rw [coeff_sum_finset]
  apply Finset.sum_eq_zero
  intro i _
  simp [Polynomial.coeff_X_pow,show k≠i.val by omega]

lemma polyToE32_vecPoly32 (x:E32) : polyToE32 (vecPoly32 x)=x := by
  ext i; exact vecPoly32_coeff x i

lemma vecPoly32_polyToE32 {p:ℝ[X]} (hp:HasCap 32 p) : vecPoly32 (polyToE32 p)=p := by
  ext k
  by_cases hk : k<33
  · exact vecPoly32_coeff (polyToE32 p) ⟨k,hk⟩
  · rw [vecPoly32_cap _ k (by omega),hp k (by omega)]

lemma vecPoly32_add (x y:E32) : vecPoly32 (x+y)=vecPoly32 x+vecPoly32 y := by
  unfold vecPoly32
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_add,add_mul]

lemma vecPoly32_smul (a:ℝ) (x:E32) : vecPoly32 (a • x)=a • vecPoly32 x := by
  unfold vecPoly32
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [poly_smul,map_mul,mul_assoc]

def vecProd32 (x y : E32) : E32 := polyToE32 (vecPoly32 x*vecPoly32 y)

theorem vecProd32_poly (p q:ℝ[X]) (hp:HasCap 32 p) (hq:HasCap 32 q) :
    vecProd32 (polyToE32 p) (polyToE32 q)=polyToE32 (p*q) := by
  rw [vecProd32,vecPoly32_polyToE32 hp,vecPoly32_polyToE32 hq]

theorem vecProd32_formula (x y:E32) (k:Fin 33) :
    vecProd32 x y k = ∑ i : Fin 33,∑ j : Fin 33,
      if i.val+j.val=k.val then x i*y j else 0 := by
  unfold vecProd32 vecPoly32
  change ((∑ i:Fin 33,C (x i)*X^i.val)*(∑ j:Fin 33,C (y j)*X^j.val)).coeff k.val=_
  rw [Finset.sum_mul,coeff_sum_finset]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,coeff_sum_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [show C (x i)*X^i.val*(C (y j)*X^j.val)=C (x i*y j)*X^(i.val+j.val) by
    rw [map_mul,pow_add]; ring,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  by_cases h : i.val+j.val=k.val
  · simp [h]
  · have hn : k.val≠i.val+j.val := Ne.symm h
    simp [h,hn]

theorem continuous_vecProd32 : Continuous (fun z : E32×E32=>vecProd32 z.1 z.2) := by
  apply continuous_pi
  intro k
  simp only [vecProd32_formula]
  exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>by
    by_cases h : i.val+j.val=k.val
    · simp only [h,ite_true]
      exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
    · simp only [h,ite_false]; exact continuous_const

@[simp] lemma vecProd32_add_left (x y z:E32) : vecProd32 (x+y) z=vecProd32 x z+vecProd32 y z := by
  rw [vecProd32,vecPoly32_add,add_mul,map_add]; rfl
@[simp] lemma vecProd32_add_right (x y z:E32) : vecProd32 x (y+z)=vecProd32 x y+vecProd32 x z := by
  rw [vecProd32,vecPoly32_add,mul_add,map_add]; rfl
@[simp] lemma vecProd32_smul_left (a:ℝ) (x y:E32) : vecProd32 (a • x) y=a • vecProd32 x y := by
  rw [vecProd32,vecPoly32_smul,smul_mul_assoc,map_smul]; rfl
@[simp] lemma vecProd32_smul_right (a:ℝ) (x y:E32) : vecProd32 x (a • y)=a • vecProd32 x y := by
  rw [vecProd32,vecPoly32_smul,mul_smul_comm,map_smul]; rfl
@[simp] lemma vecProd32_zero_left (x:E32) : vecProd32 0 x=0 := by
  calc
    vecProd32 0 x = vecProd32 ((0:ℝ) • x) x := by rw [zero_smul]
    _ = 0 := by rw [vecProd32_smul_left,zero_smul]
@[simp] lemma vecProd32_zero_right (x:E32) : vecProd32 x 0=0 := by
  calc
    vecProd32 x 0 = vecProd32 x ((0:ℝ) • x) := by rw [zero_smul]
    _ = 0 := by rw [vecProd32_smul_right,zero_smul]

#print axioms continuous_vecProd32
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.OrderedBParamReduction
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Polynomial
noncomputable section
set_option maxHeartbeats 2000000

def orderedBReadout8 (w : OrderedB.Slots ℝ) (j : Fin 8) : ℝ := w ⟨25+j.val,by omega⟩

def orderedBParam25 (w : OrderedB.Slots ℝ) : Fin 25 → ℝ :=
  reparam35To25 .product20 (OrderedB.coefficients w 0 1)

theorem orderedB_norm_left_inverse (w : OrderedB.Slots ℝ) :
    orderedBOfNorm25 (orderedBParam25 w) (orderedBReadout8 w) = w := by
  let u := orderedBParam25 w
  let ga := w 2 * w 3
  let gb := w 1 * (w 1 + 1)
  have hu0 : u 0 = w 0 := by
    change w 0+0 = w 0
    ring
  have hu1 : u 1 = 2*w 1+1 := by
    change (w 1 + 1 + w 0 * 0)+(w 1 + w 0 * 0) = 2*w 1+1
    ring
  have hu2 : u 2 = w 2+w 3 := by
    change w 2+w 3 = w 2+w 3
    rfl
  have hu3 : u 3 = w 1*(w 2+w 3)+w 3-w 0*gb := by
    change w 2*(w 1 + w 0 * 0)+(w 1 + 1 + w 0 * 0)*w 3-(w 0+0)*(w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0) = w 1*(w 2+w 3)+w 3-w 0*gb
    dsimp [ga, gb]; ring
  have hu4 : u 4 = w 7 := by
    change w 7 = w 7
    rfl
  have hu5 : u 5 = w 8 := by
    change w 8+(w 0 * 0) = w 8
    ring
  have hu6 : u 6 = w 4 := by
    change w 4 = w 4
    rfl
  have hu7 : u 7 = w 5+ga := by
    change w 5+(w 2 * w 3)+w 6*(w 0 * 0) = w 5+ga
    dsimp [ga, gb]; ring
  have hu8 : u 8 = w 6+gb := by
    change w 6+((w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0)) = w 6+gb
    dsimp [ga, gb]; ring
  have hu9 : u 9 = w 13 := by
    change w 13 = w 13
    rfl
  have hu10 : u 10 = w 14+ga := by
    change w 14+(w 2 * w 3)+w 15*(w 0 * 0) = w 14+ga
    dsimp [ga, gb]; ring
  have hu11 : u 11 = w 15+gb := by
    change w 15+((w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0)) = w 15+gb
    dsimp [ga, gb]; ring
  have hu12 : u 12 = w 9 := by
    change w 9 = w 9
    rfl
  have hu13 : u 13 = w 10+w 12*ga := by
    change w 10+w 12*(w 2 * w 3)+w 11*(w 0 * 0) = w 10+w 12*ga
    dsimp [ga, gb]; ring
  have hu14 : u 14 = w 11+w 12*gb := by
    change w 11+w 12*((w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0)) = w 11+w 12*gb
    dsimp [ga, gb]; ring
  have hu15 : u 15 = w 12 := by
    change w 12 = w 12
    rfl
  have hu16 : u 16 = w 21 := by
    change w 21 = w 21
    rfl
  have hu17 : u 17 = w 22+w 24*ga := by
    change w 22+w 24*(w 2 * w 3)+w 23*(w 0 * 0) = w 22+w 24*ga
    dsimp [ga, gb]; ring
  have hu18 : u 18 = w 23+w 24*gb := by
    change w 23+w 24*((w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0)) = w 23+w 24*gb
    dsimp [ga, gb]; ring
  have hu19 : u 19 = w 24 := by
    change w 24 = w 24
    rfl
  have hu20 : u 20 = w 16 := by
    change w 16 = w 16
    rfl
  have hu21 : u 21 = w 17+w 19*ga := by
    change w 17+w 19*(w 2 * w 3)+w 18*(w 0 * 0) = w 17+w 19*ga
    dsimp [ga, gb]; ring
  have hu22 : u 22 = w 18+w 19*gb := by
    change w 18+w 19*((w 1 + 1 + w 0 * 0)*(w 1 + w 0 * 0)) = w 18+w 19*gb
    dsimp [ga, gb]; ring
  have hu23 : u 23 = w 19 := by
    change w 19 = w 19
    rfl
  have hu24 : u 24 = w 20 := by
    change w 20 = w 20
    rfl
  let a1 := (u 1 - 1) / 2
  let bγ := a1 * (a1 + 1)
  let a3 := u 3 + u 0 * bγ - a1 * u 2
  let a2 := u 2 - a3
  let aγ := a2 * a3
  have h1 : a1 = w 1 := by dsimp [a1]; rw [hu1]; ring
  have hbγ : bγ = gb := by dsimp [bγ,gb]; rw [h1]
  have h3 : a3 = w 3 := by dsimp [a3]; rw [hu3, hu0, hbγ, h1, hu2]; ring
  have h2 : a2 = w 2 := by dsimp [a2]; rw [hu2,h3]; ring
  have haγ : aγ = ga := by dsimp [aγ,ga]; rw [h2,h3]
  funext i
  fin_cases i
  · change u 0 = w 0
    rw [hu0]
  · change a1 = w 1
    rw [h1]
  · change a2 = w 2
    rw [h2]
  · change a3 = w 3
    rw [h3]
  · change u 6 = w 4
    rw [hu6]
  · change u 7 - aγ = w 5
    rw [hu7, haγ]
    ring
  · change u 8 - bγ = w 6
    rw [hu8, hbγ]
    ring
  · change u 4 = w 7
    rw [hu4]
  · change u 5 = w 8
    rw [hu5]
  · change u 12 = w 9
    rw [hu12]
  · change u 13 - u 15 * aγ = w 10
    rw [hu13, hu15, haγ]
    ring
  · change u 14 - u 15 * bγ = w 11
    rw [hu14, hu15, hbγ]
    ring
  · change u 15 = w 12
    rw [hu15]
  · change u 9 = w 13
    rw [hu9]
  · change u 10 - aγ = w 14
    rw [hu10, haγ]
    ring
  · change u 11 - bγ = w 15
    rw [hu11, hbγ]
    ring
  · change u 20 = w 16
    rw [hu20]
  · change u 21 - u 23 * aγ = w 17
    rw [hu21, hu23, haγ]
    ring
  · change u 22 - u 23 * bγ = w 18
    rw [hu22, hu23, hbγ]
    ring
  · change u 23 = w 19
    rw [hu23]
  · change u 24 = w 20
    rw [hu24]
  · change u 16 = w 21
    rw [hu16]
  · change u 17 - u 19 * aγ = w 22
    rw [hu17, hu19, haγ]
    ring
  · change u 18 - u 19 * bγ = w 23
    rw [hu18, hu19, hbγ]
    ring
  · change u 19 = w 24
    rw [hu19]
  · change orderedBReadout8 w 0 = w 25
    rfl
  · change orderedBReadout8 w 1 = w 26
    rfl
  · change orderedBReadout8 w 2 = w 27
    rfl
  · change orderedBReadout8 w 3 = w 28
    rfl
  · change orderedBReadout8 w 4 = w 29
    rfl
  · change orderedBReadout8 w 5 = w 30
    rfl
  · change orderedBReadout8 w 6 = w 31
    rfl
  · change orderedBReadout8 w 7 = w 32
    rfl

/-- In a fixed actual output fiber, equal normalized gate coordinates force equal original ordered wires. -/
theorem orderedB_fiber_eq_of_param25 {p : E32} (w z : ReflectionB.Fiber p)
    (hpar : orderedBParam25 w.val = orderedBParam25 z.val) : w = z := by
  let u := orderedBParam25 w.val
  let rw' := orderedBReadout8 w.val
  let rz' := orderedBReadout8 z.val
  let B := wireBasis35 .product20 (OrderedB.coefficients (orderedBOfNorm25 u 0) 0 1)
  have hw : orderedBOfNorm25 u rw' = w.val := orderedB_norm_left_inverse w.val
  have hz : orderedBOfNorm25 u rz' = z.val := by
    dsimp [u,rz']; rw [hpar,orderedB_norm_left_inverse]
  have hsw : ∑ i : Fin 8, rw' i • B i = p := by
    rw [← orderedBOfNorm25_raw_readout u rw',hw]; exact w.property
  have hsz : ∑ i : Fin 8, rz' i • B i = p := by
    rw [← orderedBOfNorm25_raw_readout u rz',hz]; exact z.property
  have hli : LinearIndependent ℝ B := linearIndependent_wireBasis35 .product20 _
  have hd : ∑ i : Fin 8, (rw' i-rz' i) • B i = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,hsw,hsz,sub_self]
  have he : rw' = rz' := funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hd i)
  exact Subtype.ext (hw.symm.trans (he ▸ hz))

#print axioms orderedB_norm_left_inverse
#print axioms orderedB_fiber_eq_of_param25
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.NormPivotFiltration
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- All normalized gate parameters of any true projector representation fixing an independent target are algebraically independent. -/
theorem norm_params_independent_of_fix (s : Rank32.Shape) (u : Fin 25 → ℝ) {p : E32}
    (hi : AlgebraicIndependent ℚ p) (hf : matVec33 (normProj25 s u) p = p) :
    AlgebraicIndependent ℚ u := by
  have hmem : p ∈ Submodule.span ℝ (Set.range (normBasis25 s u)) := by
    rw [←normProj25_subspace,mem_subspaceOfProj_iff]
    exact hf
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let w : Fin 33 → ℝ := Fin.append u c
  have hgate : normGatePart33 w=u := by funext j; exact Fin.append_left u c j
  have hread : normReadPart33 w=c := by funext j; exact Fin.append_right u c j
  have hp : (fun k=>MvPolynomial.aeval w (normEvalMP33 s k))=p := by
    funext k
    rw [normEvalMP33_eval,normOutput33,hgate,hread,finsetSum_coeff]
    simp_rw [normBasis25R_real,Polynomial.coeff_C_mul]
    have he := congrFun hc k
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] using he
  have hw := polynomial_input_independent33 (normEvalMP33 s) w (by rwa [hp])
  rw [←hgate]
  exact hw.comp (Fin.castAdd 8) (Fin.castAdd_injective 25 8)

/-- The pivot filtration of equal actual normalized spaces forces each monic gate difference into the preceding span. -/
theorem normProj_eq_lower_rel (s : Rank32.Shape) (u v : Fin 25 → ℝ)
    (he : normProj25 s u = normProj25 s v) (i : Fin 8) :
    ∃ c : Fin 8 → ℝ, (∀ j : Fin 8, i ≤ j → c j = 0) ∧
      normPolyBasis25 s v i - normPolyBasis25 s u i = ∑ j : Fin 8, c j • normPolyBasis25 s u j := by
  obtain ⟨hmono,hle32,_⟩ := wirePolyBasis35_triangular s 0
  have htu := normPolyBasis25_triangular s u
  have htv := normPolyBasis25_triangular s v
  have hspan : Submodule.span ℝ (Set.range (normBasis25 s u)) =
      Submodule.span ℝ (Set.range (normBasis25 s v)) := by
    rw [←normProj25_subspace,←normProj25_subspace,he]
  have hm : normBasis25 s v i - normBasis25 s u i ∈ Submodule.span ℝ (Set.range (normBasis25 s u)) := by
    have h1 : normBasis25 s v i ∈ Submodule.span ℝ (Set.range (normBasis25 s u)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    have h2 : normBasis25 s u i ∈ Submodule.span ℝ (Set.range (normBasis25 s u)) := Submodule.subset_span ⟨i,rfl⟩
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  have hrow (j : Fin 8) (hij : i ≤ j) :
      (normPolyBasis25 s v i - normPolyBasis25 s u i).coeff (wirePivotDeg s j) = 0 := by
    rw [coeff_sub]
    rcases eq_or_lt_of_le hij with rfl|hi
    · rw [(htu i).2,(htv i).2,sub_self]
    · rw [(htu i).1 _ (hmono hi),(htv i).1 _ (hmono hi),sub_self]
  have hcz : ∀ j : Fin 8, i ≤ j → c j = 0 := by
    suffices hall : ∀ m : ℕ, m < 8 → ∀ j : Fin 8, 7 - m ≤ j.val → i ≤ j → c j = 0 by
      intro j hj; exact hall 7 (by decide) j (by omega) hj
    intro m
    induction m with
    | zero =>
      intro _ j hj hij
      have hj7 : j = 7 := Fin.ext (by omega)
      subst j
      let d : Fin 33 := ⟨wirePivotDeg s 7,Nat.lt_succ_of_le (hle32 7)⟩
      have hd := congrFun hc d
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] at hd
      rw [Finset.sum_eq_single (7 : Fin 8)] at hd
      · dsimp [d] at hd
        rw [(htu 7).2,mul_one,←coeff_sub,hrow 7 hij] at hd
        exact hd
      · intro j _ hj7
        have hjlt : j < 7 := lt_of_le_of_ne (Fin.le_last j) hj7
        dsimp [d]; rw [(htu j).1 _ (hmono hjlt),mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ 7)).elim
    | succ m ih =>
      intro _ j hj hij
      by_cases hgt : 7-m ≤ j.val
      · exact ih (by omega) j hgt hij
      · let d : Fin 33 := ⟨wirePivotDeg s j,Nat.lt_succ_of_le (hle32 j)⟩
        have hd := congrFun hc d
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] at hd
        rw [Finset.sum_eq_single j] at hd
        · dsimp [d] at hd
          rw [(htu j).2,mul_one,←coeff_sub,hrow j hij] at hd
          exact hd
        · intro k _ hne
          rcases lt_trichotomy k.val j.val with hlt|heq|hgt'
          · dsimp [d]; rw [(htu k).1 _ (hmono hlt),mul_zero]
          · exact (hne (Fin.ext heq)).elim
          · rw [ih (by omega) k (by omega) (hij.trans (Nat.le_of_lt hgt')),zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  refine ⟨c,hcz,?_⟩
  ext k
  rw [coeff_sub,coeff_sum_finset]
  simp_rw [poly_coeff_smul]
  by_cases hk : k < 33
  · have hh := congrFun hc ⟨k,hk⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,normBasis25,polyToE32,LinearMap.coe_mk,AddHom.coe_mk] using hh.symm
  · rw [(htu i).1 _ (by have := hle32 i; omega),(htv i).1 _ (by have := hle32 i; omega),sub_self]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [(htu j).1 _ (by have := hle32 j; omega),mul_zero]

#print axioms norm_params_independent_of_fix
#print axioms normProj_eq_lower_rel
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BNormRankData
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1000000

inductive BTest where
  | dLow | mHigh | mLow | fW | fU deriving DecidableEq

def BTest.count : BTest → ℕ
  | .dLow => 8 | .mHigh => 15 | .mLow => 9 | .fW => 21 | .fU => 12

/-- Exact polynomial generators of the recovery tests, in the original noncentered B model. -/
def bRankPolys {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) : List R[X] :=
  let b := normBasis25R .product20 u
  let V := [b 0,b 1,b 2,b 3,b 4,b 5]
  let V8 := [b 0,b 1,b 2,b 3,b 4]
  let Ld := b 3 + C (u 4) * b 1 + C (u 5) * b 2
  let Lm := b 4 + C (u 9) * b 1 + C (u 10) * b 2 + C (u 11) * b 3
  let Lf := b 5 + C (u 16) * b 1 + C (u 17) * b 2 + C (u 18) * b 3 + C (u 19) * b 4
  let V2 := V ++ [b 5*b 5,b 5*b 4,b 5*b 3,b 5*b 2,b 5*b 1,b 4*b 4,b 4*b 2,b 4*b 1,b 3*b 2,b 3*b 1,X^3]
  match t with
  | .dLow => V8 ++ [Ld*b 1,Ld*b 2,Ld*b 3]
  | .mHigh => V ++ [b 4*b 2,b 4*b 1,b 3*b 2,b 3*b 1,X^3,b 5*b 3,b 5*b 2,b 5*b 1,b 4*b 4]
  | .mLow => V ++ [Lm*b 1,Lm*b 2,Lm*b 3]
  | .fW => V2 ++ [b 6*b 1,b 6*b 2,b 6*b 3,b 6*b 4]
  | .fU => V ++ [b 6,Lf*b 1,Lf*b 2,Lf*b 3,Lf*b 4,Lf*b 5]

def bRankCol {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) (j : Fin t.count) : R[X] :=
  (bRankPolys t u).getD j.val 0

def bRankMat {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) : Matrix (Fin t.count) (Fin t.count) R :=
  fun i j => (bRankCol t u j).coeff i.val

theorem bRankPolys_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : BTest) (u : Fin 25 → R) : (bRankPolys t u).map (Polynomial.map f) = bRankPolys t (f ∘ u) := by
  cases t <;> simp [bRankPolys, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, normBasis25R_map]

theorem bRankCol_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : BTest) (u : Fin 25 → R) (j : Fin t.count) : (bRankCol t u j).map f = bRankCol t (f ∘ u) j := by
  unfold bRankCol
  rw [←bRankPolys_map f]
  simpa only [Polynomial.map_zero] using (List.getD_map (bRankPolys t u) (d:=0) (n:=j.val) (Polynomial.map f)).symm

theorem bRankMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : BTest) (u : Fin 25 → R) : (bRankMat t u).map f = bRankMat t (f ∘ u) := by
  ext i j
  change f ((bRankCol t u j).coeff i.val) = (bRankCol t (f ∘ u) j).coeff i.val
  rw [←bRankCol_map f, Polynomial.coeff_map]

/-- A nonzero determinant at one exact rational sample supplies the generic rank without numerical approximation. -/
theorem bRank_generic_of_witness (t : BTest) (w : Fin 25 → ℚ)
    (h : (bRankMat t w).det ≠ 0) (u : Fin 25 → ℝ) (hi : AlgebraicIndependent ℚ u) :
    LinearIndependent ℝ (bRankCol t u) := by
  let M := bRankMat t (MvPolynomial.X : Fin 25 → MvPolynomial (Fin 25) ℚ)
  have hne : M.det ≠ 0 := by
    intro hz
    have hh := congrArg (MvPolynomial.aeval w) hz
    rw [map_zero, AlgHom.map_det] at hh
    change (M.map (MvPolynomial.aeval w)).det = 0 at hh
    have he : (MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ →ₐ[ℚ] ℚ) ∘ MvPolynomial.X = w := funext fun i=>MvPolynomial.aeval_X _ _
    have hm := bRankMat_map (MvPolynomial.aeval w).toRingHom t (MvPolynomial.X : Fin 25 → MvPolynomial (Fin 25) ℚ)
    change M.map (MvPolynomial.aeval w) = bRankMat t ((MvPolynomial.aeval w : MvPolynomial (Fin 25) ℚ →ₐ[ℚ] ℚ) ∘ MvPolynomial.X) at hm
    rw [he] at hm
    rw [hm] at hh
    exact h hh
  have he : (MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ →ₐ[ℚ] ℝ) ∘ MvPolynomial.X = u := funext fun i=>MvPolynomial.aeval_X _ _
  have hm := bRankMat_map (MvPolynomial.aeval u).toRingHom t (MvPolynomial.X : Fin 25 → MvPolynomial (Fin 25) ℚ)
  change M.map (MvPolynomial.aeval u) = bRankMat t ((MvPolynomial.aeval u : MvPolynomial (Fin 25) ℚ →ₐ[ℚ] ℝ) ∘ MvPolynomial.X) at hm
  rw [he] at hm
  have hn : (bRankMat t u).det ≠ 0 := by
    intro hz
    rw [←hm] at hz
    have hmap := (MvPolynomial.aeval u).toRingHom.map_det M
    change MvPolynomial.aeval u M.det = (M.map (MvPolynomial.aeval u)).det at hmap
    exact hne ((algebraicIndependent_iff_injective_aeval.mp hi) ((hmap.trans hz).trans (map_zero _).symm))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : (bRankMat t u) *ᵥ c = 0 := by
    funext i
    have hh := congrArg (fun p : ℝ[X]=>p.coeff i.val) hc
    rw [coeff_sum_finset] at hh
    simp only [poly_coeff_smul, coeff_zero] at hh
    change ∑ j : Fin t.count, (bRankCol t u j).coeff i.val * c j = 0
    simpa only [mul_comm] using hh
  exact fun j => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn hvec) j

#print axioms bRank_generic_of_witness
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BNormRankLists
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix Degree30
noncomputable section
set_option maxHeartbeats 1000000

/-- Generic list evaluation; the proof is the existing Degree30 list-to-polynomial argument, polymorphic in the coefficient ring. -/
def readPolyR {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | c::cs => C c + X * readPolyR cs

theorem readPolyR_add {R : Type*} [CommRing R] (a b : List R) : readPolyR (padd a b) = readPolyR a + readPolyR b := by
  induction a generalizing b with
  | nil => simp [padd,readPolyR]
  | cons a l ih => cases b <;> simp [padd,readPolyR,ih]; ring

theorem readPolyR_scale {R : Type*} [CommRing R] (c : R) (a : List R) : readPolyR (pscale c a) = C c * readPolyR a := by
  induction a with
  | nil => simp [pscale,readPolyR]
  | cons a l ih =>
    change C (c*a) + X * readPolyR (pscale c l) = C c * (C a + X * readPolyR l)
    rw [ih,map_mul]; ring

theorem readPolyR_mul {R : Type*} [CommRing R] (a b : List R) : readPolyR (pmul a b) = readPolyR a * readPolyR b := by
  induction a with
  | nil => simp [pmul,readPolyR]
  | cons a l ih => rw [pmul,readPolyR_add,readPolyR_scale]; simp [readPolyR,ih]; ring

theorem readPolyR_coeff {R : Type*} [CommRing R] (a : List R) (i : ℕ) : (readPolyR a).coeff i = a.getD i 0 := by
  induction a generalizing i with
  | nil => simp [readPolyR]
  | cons a l ih => cases i <;> simp [readPolyR,coeff_X_mul,ih]

local infixl:65 " ⊞ " => padd
local infixl:70 " ⊠ " => pmul
local infixr:73 " ▷ " => pscale

def normBLists {R : Type*} [CommRing R] (u : Fin 25 → R) : Fin 8 → List R :=
  let x : List R := [0,1]
  let a := x ⊠ x
  let B := [0,0,0,u 0,1]
  let H := B ⊠ B ⊞ u 1 ▷ (a ⊠ B) ⊞ u 2 ▷ (x ⊠ B) ⊞ u 3 ▷ [0,0,0,1]
  let T := (B ⊞ u 4 ▷ x ⊞ u 5 ▷ a) ⊠ (H ⊞ u 6 ▷ x ⊞ u 7 ▷ a ⊞ u 8 ▷ B)
  let M := (H ⊞ u 9 ▷ x ⊞ u 10 ▷ a ⊞ u 11 ▷ B) ⊠ (T ⊞ u 12 ▷ x ⊞ u 13 ▷ a ⊞ u 14 ▷ B ⊞ u 15 ▷ H)
  let Z := (T ⊞ u 16 ▷ x ⊞ u 17 ▷ a ⊞ u 18 ▷ B ⊞ u 19 ▷ H) ⊠ (M ⊞ u 20 ▷ x ⊞ u 21 ▷ a ⊞ u 22 ▷ B ⊞ u 23 ▷ H ⊞ u 24 ▷ T)
  fun j => match j.val with | 0 => [1] | 1 => x | 2 => a | 3 => B | 4 => H | 5 => T | 6 => M | _ => Z

theorem read_normBLists {R : Type*} [CommRing R] (u : Fin 25 → R) (j : Fin 8) :
    readPolyR (normBLists u j) = normBasis25R .product20 u j := by
  have hB : readPolyR ([0,0,0,u 0,1] : List R) = X^4 + C (u 0) * X^3 := by simp [readPolyR]; ring
  have hx : readPolyR ([0,1] : List R) = X := by simp [readPolyR]
  have hx3 : readPolyR ([0,0,0,1] : List R) = X^3 := by simp [readPolyR]; ring
  fin_cases j <;> simp only [normBLists,normBasis25R,Fin.isValue,readPolyR_add,readPolyR_mul,readPolyR_scale,hB,hx,hx3] ; simp [readPolyR]

def bRankLists {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) : List (List R) :=
  let b := normBLists u
  let V := [b 0,b 1,b 2,b 3,b 4,b 5]
  let V8 := [b 0,b 1,b 2,b 3,b 4]
  let Ld := b 3 ⊞ u 4 ▷ b 1 ⊞ u 5 ▷ b 2
  let Lm := b 4 ⊞ u 9 ▷ b 1 ⊞ u 10 ▷ b 2 ⊞ u 11 ▷ b 3
  let Lf := b 5 ⊞ u 16 ▷ b 1 ⊞ u 17 ▷ b 2 ⊞ u 18 ▷ b 3 ⊞ u 19 ▷ b 4
  let V2 := V ++ [b 5⊠b 5,b 5⊠b 4,b 5⊠b 3,b 5⊠b 2,b 5⊠b 1,b 4⊠b 4,b 4⊠b 2,b 4⊠b 1,b 3⊠b 2,b 3⊠b 1,[0,0,0,1]]
  match t with
  | .dLow => V8 ++ [Ld⊠b 1,Ld⊠b 2,Ld⊠b 3]
  | .mHigh => V ++ [b 4⊠b 2,b 4⊠b 1,b 3⊠b 2,b 3⊠b 1,[0,0,0,1],b 5⊠b 3,b 5⊠b 2,b 5⊠b 1,b 4⊠b 4]
  | .mLow => V ++ [Lm⊠b 1,Lm⊠b 2,Lm⊠b 3]
  | .fW => V2 ++ [b 6⊠b 1,b 6⊠b 2,b 6⊠b 3,b 6⊠b 4]
  | .fU => V ++ [b 6,Lf⊠b 1,Lf⊠b 2,Lf⊠b 3,Lf⊠b 4,Lf⊠b 5]

theorem bRankLists_read {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) :
    (bRankLists t u).map readPolyR = bRankPolys t u := by
  have hx3 : readPolyR ([0,0,0,1] : List R) = X^3 := by simp [readPolyR]; ring
  cases t <;> simp [bRankLists,bRankPolys,read_normBLists,readPolyR_add,readPolyR_mul,readPolyR_scale,hx3]

def bRankListMat {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) : Matrix (Fin t.count) (Fin t.count) R :=
  fun i j => ((bRankLists t u).getD j.val []).getD i.val 0

theorem bRankMat_eq_list {R : Type*} [CommRing R] (t : BTest) (u : Fin 25 → R) : bRankMat t u = bRankListMat t u := by
  ext i j
  unfold bRankMat bRankCol bRankListMat
  rw [←bRankLists_read, ←show readPolyR ([] : List R) = 0 from rfl,List.getD_map,readPolyR_coeff]

#print axioms bRankMat_eq_list
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
