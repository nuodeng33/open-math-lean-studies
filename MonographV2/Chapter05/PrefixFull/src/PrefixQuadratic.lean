import PrefixCoreEval
import PrefixSymmetricRecord
import PrefixAlgebraicRank
open MultiplicationBudget
open Polynomial Matrix MultiplicationBudget.BudgetAsymptotics.Circuit MultiplicationBudget.ReverseBounds
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section
open scoped Classical
variable {K:Type} [Field K] {j n:ℕ}
def linRow (row:Fin n→K[X]) (a:Fin n→K):K[X]:=∑ i,a i • row i
def quadRow (row:Fin n→K[X]) (M:Matrix (Fin n) (Fin n) K):K[X]:=∑ i,∑ k,M i k • (row i*row k)
def qmat (a b:Fin j→Fin n→K):Matrix (Fin n) (Fin n) K:= fun i k=>∑ t,(a t i*b t k+b t i*a t k)
 theorem qmat_sym (a b:Fin j→Fin n→K) : ∀ i k,qmat a b i k=qmat a b k i := by
  intro i k;unfold qmat
  apply Finset.sum_congr rfl;intro t _;ring
 theorem lin_mul (row:Fin n→K[X]) (a b:Fin n→K) :
    linRow row a * linRow row b=∑ i,∑ k,(a i*b k) • (row i*row k) := by
  unfold linRow
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  simp only [smul_eq_C_mul,C_mul]
  ring
 theorem quad_qmat (row:Fin n→K[X]) (a b:Fin j→Fin n→K) :
    quadRow row (qmat a b)=(2:K) • (∑ t,linRow row (a t)*linRow row (b t)) := by
  calc
    _ = ∑ i:Fin n,∑ k:Fin n,∑ t:Fin j,(a t i*b t k+b t i*a t k) • (row i*row k) := by simp only [quadRow,qmat,Finset.sum_smul]
    _ = ∑ i:Fin n,∑ t:Fin j,∑ k:Fin n,(a t i*b t k+b t i*a t k) • (row i*row k) := by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _ = ∑ t:Fin j,∑ i:Fin n,∑ k:Fin n,(a t i*b t k+b t i*a t k) • (row i*row k) := by rw [Finset.sum_comm]
    _ = ∑ t:Fin j,(linRow row (a t)*linRow row (b t)+linRow row (b t)*linRow row (a t)) := by
      apply Finset.sum_congr rfl;intro t _
      simp only [add_smul,Finset.sum_add_distrib,←lin_mul]
    _ = _ := by rw [Finset.smul_sum];apply Finset.sum_congr rfl;intro t _;rw [two_smul,mul_comm (linRow row (b t))]
 theorem qmat_rank (a b:Fin j→Fin n→K) :
    Module.finrank K (Submodule.span K (Set.range (qmat a b).col))≤min n (2*j) := by
  classical
  let w:Fin (j+j)→Fin n→K:=Fin.addCases a b
  let S:=Submodule.span K (Set.range w)
  have ha (t:Fin j):a t∈S:=Submodule.subset_span ⟨t.castAdd j,by simp [w]⟩
  have hb (t:Fin j):b t∈S:=Submodule.subset_span ⟨t.natAdd j,by simp only [w,Fin.addCases_right]⟩
  have hmem (k:Fin n):(qmat a b).col k∈S:=by
    have he:(qmat a b).col k=∑ t:Fin j,(b t k • a t+a t k • b t):=by
      funext i
      simp only [Matrix.col_apply,qmat,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl;intro t _;ring
    rw [he]
    exact S.sum_mem fun t _=>S.add_mem (S.smul_mem _ (ha t)) (S.smul_mem _ (hb t))
  have hsub:Submodule.span K (Set.range (qmat a b).col)≤S:=Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩;exact hmem k)
  apply le_min
  · exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi,Fintype.card_fin])
  · have hle:=Submodule.finrank_mono hsub
    have hS : Module.finrank K S≤j+j :=
      (finrank_range_le_card (R:=K) w).trans_eq (Fintype.card_fin _)
    exact hle.trans (hS.trans_eq (by omega))
abbrev quadFeeCap := Screen.qcap

lemma quad_fee_step {p:ℕ} (hp:p<n) : quadFee n p ≤ quadFee n (p+1) := by
  have low := MultiplicationBudget.CutRanks.triangle_card p
  have high := MultiplicationBudget.CutRanks.triangle_card (p+1)
  unfold quadFee
  rw [show n-p=n-(p+1)+1 by omega]
  nlinarith only [low, high, Nat.zero_le (n-(p+1))]

lemma quad_fee_mono {p r:ℕ} (hpr:p≤r) (hr:r≤n) : quadFee n p ≤ quadFee n r := by
  induction r, hpr using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (quad_fee_step (by omega))

theorem quad_fee_cap {p:ℕ} (hp:p≤min n (2*j)) : quadFee n p≤quadFeeCap n j := by
  have tt := MultiplicationBudget.CutRanks.triangle_card (min n (2*j))
  have eq : quadFeeCap n j = quadFee n (min n (2*j)) := by
    unfold quadFeeCap Screen.qcap quadFee
    dsimp only
    rw [←tt,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [eq]
  exact quad_fee_mono hp (min_le_left ..)

variable [CharZero K]
 theorem over_add' {S:IntermediateField ℚ K} {p q:K[X]} (hp:Over S p) (hq:Over S q) : Over S (p+q) := by
  intro i;rw [coeff_add];exact S.add_mem (hp i) (hq i)
 theorem over_C' {S:IntermediateField ℚ K} {a:K} (ha:a∈S) : Over S (C a) := by
  intro i;rw [coeff_C];split;exact ha;exact S.zero_mem
 theorem over_smul' {S:IntermediateField ℚ K} {a:K} {p:K[X]} (ha:a∈S) (hp:Over S p) : Over S (a • p) := by
  intro i;rw [smul_eq_C_mul,coeff_C_mul];exact S.mul_mem ha (hp i)
 theorem lin_over {S:IntermediateField ℚ K} {row:Fin n→K[X]} {a:Fin n→K}
    (hr:∀ i,Over S (row i)) (ha:∀ i,a i∈S) : Over S (linRow row a) := by
  intro i;rw [linRow,finsetSum_coeff]
  exact S.sum_mem fun k _=>over_smul' (ha k) (hr k) i
 theorem quad_over {S:IntermediateField ℚ K} {row:Fin n→K[X]} {M:Matrix (Fin n) (Fin n) K}
    (hr:∀ i,Over S (row i)) (hM:∀ i k,M i k∈S) : Over S (quadRow row M) := by
  intro i;rw [quadRow,finsetSum_coeff]
  apply S.sum_mem;intro k _
  rw [finsetSum_coeff]
  exact S.sum_mem fun a _=>over_smul' (hM k a) ((hr k).mul (hr a)) i
omit [CharZero K] in
theorem lin_mem {V:Space K} {row:Fin n→K[X]} (hr:∀ i,row i∈V) (a:Fin n→K) : linRow row a∈V :=
  V.sum_mem fun i _=>V.smul_mem _ (hr i)
 theorem parallel_quadratic_repr {V:Space K} {p:K[X]} {S:IntermediateField ℚ K}
    (B:PositiveBasis S V n) (unit:(1:K[X])∈V)
    (hex : ∃ v∈V, ∃ x y:Fin j→K[X], (∀ i,x i∈V) ∧ (∀ i,y i∈V) ∧ p=v+∑ i,x i*y i) :
    ∃ c:K,∃ d:Fin n→K,∃ a b:Fin j→Fin n→K,
      p=C c+linRow B.row d+(2:K)⁻¹ • quadRow B.row (qmat a b) := by
  classical
  obtain ⟨v,hv,x,y,hx,hy,he⟩:=hex
  choose cx a ha using fun t=>B.repr (x t) (hx t)
  choose cy b hb using fun t=>B.repr (y t) (hy t)
  let w (t:Fin j):=C (cx t*cy t)+cx t • linRow B.row (b t)+cy t • linRow B.row (a t)
  have hw (t:Fin j):w t∈V:=V.add_mem (V.add_mem (MultiplicationBudget.KhanBounds.scalar_mem unit _)
       (V.smul_mem _ (lin_mem B.mem _))) (V.smul_mem _ (lin_mem B.mem _))
  let v0:=v+∑ t,w t
  have hv0:v0∈V:=V.add_mem hv (V.sum_mem fun t _=>hw t)
  have prod (t:Fin j):x t*y t=w t+linRow B.row (a t)*linRow B.row (b t) := by
    rw [ha t,hb t]
    simp only [w,linRow,smul_eq_C_mul,C_mul]
    ring
  have ep:p=v0+∑ t,linRow B.row (a t)*linRow B.row (b t):=by
    rw [he];simp_rw [prod,Finset.sum_add_distrib];unfold v0;ring
  obtain ⟨c,d,ev⟩:=B.repr v0 hv0
  have hq:(2:K)⁻¹ • quadRow B.row (qmat a b)=∑ t,linRow B.row (a t)*linRow B.row (b t):=by
    rw [quad_qmat,smul_smul,inv_mul_cancel₀ (by norm_num : (2:K)≠0),one_smul]
  refine ⟨c,d,a,b,?_⟩
  rw [ep,ev,←hq];rfl
/-- The suffix quadratics have no coefficient at twice the top pivot. -/
def MissingSquare (V : Space K) (r : ℕ) : Prop :=
  ∃ x:ℕ, 0<x ∧ r<2*x ∧ (∀ v∈V,v.natDegree≤x) ∧ ∃ v∈V,v.natDegree=x

lemma missing_diagonal {V:Space K} {S:IntermediateField ℚ K} {r:ℕ} {p:K[X]}
    (B:PositiveBasis S V n) {c:K} {d:Fin n→K} {M:Matrix (Fin n) (Fin n) K}
    (he:p=C c+linRow B.row d+(2:K)⁻¹ • quadRow B.row M)
    (hd:p.natDegree=r) (gap:MissingSquare V r) : ∃ i,M i i=0 := by
  obtain ⟨x,hx,hr,hu,hxV⟩ := gap
  obtain ⟨i,hi⟩ := B.delta x hx hxV
  have coeffs (u v:Fin n) : (B.row u*B.row v).coeff (x+x) =
      (if u=i then (1:K) else 0) * (if v=i then (1:K) else 0) := by
    rw [coeff_mul_add_eq_of_natDegree_le (hu _ (B.mem u)) (hu _ (B.mem v)),hi,hi]
  have htop : (quadRow B.row M).coeff (x+x) = M i i := by
    simp only [quadRow,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul,coeffs]
    simp
  have hlin := hu _ (lin_mem B.mem d)
  have zero : p.coeff (x+x)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [he,coeff_add,coeff_add,coeff_C,ite_eq_right (by omega : ¬x+x=0),
    coeff_eq_zero_of_natDegree_lt (by omega : (linRow B.row d).natDegree < x+x),
    zero_add,zero_add,smul_eq_C_mul,coeff_C_mul,htop] at zero
  exact ⟨i,(mul_eq_zero.mp zero).resolve_left (inv_ne_zero (by norm_num))⟩

lemma quadratic_generators (s:Finset K) (a b:Fin j→Fin n→K) (d:ℕ)
    (hj:0<j) (hd:d≤1) (miss:d=1→∃ i,qmat a b i i=0) :
    ∃ t:Finset K,t.card+d≤quadFeeCap n j ∧ ∀ i k,qmat a b i k∈generated (s∪t) := by
  let M:=qmat a b
  let p:=Module.finrank K (Submodule.span K (Set.range M.col))
  obtain ⟨t,ht,save,hM⟩ := symmetric_finite_record s M (qmat_sym a b)
  have cap : quadFee n p≤quadFeeCap n j := quad_fee_cap (qmat_rank a b)
  refine ⟨t,?_,hM⟩
  by_cases h0:d=0
  · rw [h0,Nat.add_zero]
    exact ht.trans cap
  have one : d=1 := by omega
  rw [one]
  by_cases pos:0<p
  · exact (save pos (miss one)).trans cap
  have hp : p=0 := by omega
  change t.card≤quadFee n p at ht
  rw [hp,quadFee] at ht
  have t0 := MultiplicationBudget.CutRanks.triangle_card 0
  have t1 := MultiplicationBudget.CutRanks.triangle_card 1
  obtain ⟨i,_⟩ := miss one
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  apply le_trans _ (quad_fee_cap (p:=1) (by omega : 1≤min n (2*j)))
  unfold quadFee
  omega

variable {F:Type} [Field F] [Algebra ℚ F] [Algebra F K] [IsScalarTower ℚ F K]
 theorem parallel_readout_rank_repr {V:Space K} {p:K[X]} {s:Finset K} {r q:ℕ}
    (B:PositiveBasis (generated s) V n) (unit:(1:K[X])∈V)
    (hex : ∃ v∈V, ∃ x y:Fin j→K[X], (∀ i,x i∈V) ∧ (∀ i,y i∈V) ∧ p=v+∑ i,x i*y i)
    (hi:AlgebraicIndependent F (fun i:Fin (r+1)=>p.coeff i.val))
    (hq:trRank (F:=F) s≤(q:ℕ∞)) (credit:ℕ) (hj:0<j) (hc:credit≤1)
    (deg:credit=1→p.natDegree=r ∧ MissingSquare V r) :
    r+1+credit≤q+quadFeeCap n j+(n+1) := by
  classical
  obtain ⟨c,d,a,b,he⟩:=parallel_quadratic_repr B unit hex
  obtain ⟨t,htcap,hM⟩ := quadratic_generators s a b credit hj hc
    (fun h => missing_diagonal B he (deg h).1 (deg h).2)
  let w:Finset K:=insert c (Finset.univ.image d)
  have hw:w.card≤n+1:=(Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)
  let S:=generated ((s∪t)∪w)
  have hst:generated (s∪t)≤S:=generated_mono Finset.subset_union_left
  have hs:generated s≤S:=(generated_mono Finset.subset_union_left).trans hst
  have oc:c∈S:=in_generated (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have od (i:Fin n):d i∈S:=in_generated (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have htwo:(2:K)∈S:=by simp
  have hpS:Over S p:=by
    rw [he]
    exact over_add' (over_add' (over_C' oc) (lin_over (fun i=>(B.fieldRow i).mono hs) od))
      (over_smul' (S.inv_mem htwo) (quad_over (fun i=>(B.fieldRow i).mono hs) (fun i k=>hst (hM i k))))
  have hr1:=trRank_add_new (F:=F) hq (show t.card≤t.card from le_rfl)
  have hr2:=trRank_add_new (F:=F) hr1 hw
  have hr3:=trRank_readout (F:=F) hi (fun i=>hpS i.val)
  have count : r+1≤q+t.card+(n+1) := by exact_mod_cast hr3.trans hr2
  omega
#print axioms parallel_readout_rank_repr
end
end MF25.PrefixFreedom
