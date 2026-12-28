module
public import Hist56.Pricing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

-- TransparentBudget.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport
open MF25.ChapterSix.PackedShapes MF25.ChapterSix.LowColumns MF25.ChapterSix.MainBudget
def pairSum (v : ℕ×ℕ) := v.1+v.2
def first (D : Finset ℕ) (a b : ℕ) : List ℕ :=
  (D.val+(pairRows D a b).val.map pairSum).sort
def second (D : Finset ℕ) (a b : ℕ) : List ℕ :=
  0::1::((allPairs D a b).val.map pairSum).sort
theorem perFirst (D : Finset ℕ) (a b : ℕ) :
    (first D a b).Perm (rowDegrees D a b) := by
  apply Multiset.coe_eq_coe.mp
  simp only [first,rowDegrees,Multiset.sort_eq,←Multiset.coe_add,←Multiset.map_coe,Finset.coe_toList];rfl
theorem perSecond (D : Finset ℕ) (a b : ℕ) :
    (second D a b).Perm (degrees D a b) := by
  apply List.Perm.cons;apply List.Perm.cons
  apply Multiset.coe_eq_coe.mp
  simp only [Multiset.sort_eq,←Multiset.map_coe,Finset.coe_toList];rfl
def fee (R : List ℕ) (h u : ℕ) :=
  min R.length (u + 1 + (R.filter (fun i => decide (u < i))).length) - h
def finalFee (R S : List ℕ) (h start : ℕ) :=
  (R++S).foldr (fun u k => min (fee R h u) (min (fee S h u) k)) start
def fee56 (D : Finset ℕ) (a b z : ℕ) :=
  finalFee (first D a b) (second D a b) (D.card+1+(highRows D a b z).card) (best D a b z z)
theorem fee_eq {R S : List ℕ} (h : R.Perm S) (k u : ℕ) : fee R k u=fee S k u := by
  rw [fee,fee,h.length_eq,(h.filter _).length_eq]
theorem feq (D : Finset ℕ) (a b z : ℕ) : fee56 D a b z = charge D a b z := by
  unfold fee56 finalFee charge bounds
  let A := rowDegrees D a b
  let B := degrees D a b
  let h := D.card+1+(highRows D a b z).card
  have eq (u) : fee (first D a b) h u=packFee D a b z u := fee_eq (perFirst D a b) _ _
  have eq' (u) : fee (second D a b) h u=globalFee D a b z u := fee_eq (perSecond D a b) _ _
  change (first D a b++second D a b).foldr (fun u k => min (fee _ h u) (min (fee _ h u) k)) _ = _
  simp_rw [eq,eq']
  apply ((perFirst D a b).append (perSecond D a b)).foldr_eq'
  intros;simp only [min_assoc,min_left_comm,min_comm]
def cash : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => cash l+fee56 (gatePivots l) a b z
theorem cash_eq (l : GateWord) : cash l=total l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨a,b,z⟩;rw [cash,total,ih,feq]
theorem count_two {G : List ℕ} {i j : Fin G.length} (neq : i≠j) (eq : G.get i=G.get j) :
    2≤G.count (G.get i) := by
  induction G with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => contradiction
      | succ j =>
        change a=L.get j at eq
        change 2≤(a::L).count a
        have hh := List.one_le_count_iff.mpr (eq ▸ List.get_mem L j)
        rw [List.count_cons_self];omega
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change L.get i=a at eq
        change 2≤(a::L).count (L.get i)
        rw [eq,List.count_cons_self]
        have hh := List.one_le_count_iff.mpr (eq ▸ List.get_mem L i)
        omega
      | succ j =>
        have he : i≠j := fun hij => neq (hij ▸ rfl)
        have hh := ih he eq
        change 2≤(a::L).count (L.get i)
        rw [List.count_cons]; omega
def candidate (R : List ℕ) (z : ℕ) :=
  z∈R ∨ ∃ u∈R, z<u ∧ 2≤R.count u
instance (R : List ℕ) (z : ℕ) : Decidable (candidate R z) := by unfold candidate;infer_instance
theorem admit_shape {D : Finset ℕ} {a b z : ℕ} (hh : possible (degrees D a b) z) :
    candidate (second D a b) z := by
  have hp := perSecond D a b
  rcases hh with hh|⟨i,j,hij,eq,hi⟩
  · exact Or.inl (hp.mem_iff.mpr hh)
  let x := (degrees D a b).get i
  exact Or.inr ⟨x,hp.mem_iff.mpr (List.get_mem ..),hi, by
    rw [hp.count_eq x];exact count_two hij eq⟩
#print axioms cash_eq
#print axioms admit_shape
end MF25.ChapterSix.Table56
end

-- GramCharge.lean
section
namespace MF25.ChapterSix.GramCharge
open StructureCompetition.PencilSelection
noncomputable section
variable {d : ℕ} {D Z : Finset ℕ}
variable {v : ℕ → Fin d → ℝ}
abbrev Form (d : ℕ) := (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ

/-- A basis of the actual gate-factor columns, extending the prescribed independent rows. -/
theorem choose_rows (hs : LinearIndepOn ℝ v (Z:Set ℕ)) (hZD : Z⊆D) :
    ∃ B : Finset ℕ, B⊆D ∧ Z⊆B ∧ B.card ≤ d ∧
    ∀ i∈D, ∃ c : B→ℝ, (∑ b, c b • v b.val) = v i := by
  obtain ⟨T,hTD,hZT,hsp,hi⟩ := exists_linearIndepOn_extension hs (show (Z:Set ℕ)⊆D from hZD)
  let hf := D.finite_toSet.subset hTD
  let B := hf.toFinset
  have he : (B:Set ℕ)=T := hf.coe_toFinset
  have hI : LinearIndependent ℝ (fun b : B => v b.val) := by
    change LinearIndepOn ℝ v (B:Set ℕ); rwa [he]
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i hi; apply hTD;exact he ▸ (show i∈(B:Set ℕ) from hi)
  · intro i hi; change i∈(B:Set ℕ);rw [he];exact hZT hi
  · simpa using hI.fintype_card_le_finrank
  intro i hi
  apply (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp
  rw [he]
  exact hsp (Set.mem_image_of_mem _ hi)

def cost (n q u : ℕ) := (n-q)*q + q.choose 2 + (q-u)

/-- The symmetric Gram data over the coefficient field, with zero entries on chosen
independent diagonal rows omitted. This bound concerns the Gram values, not coordinates
of a chosen Euclidean basis, so it requires no changes of the original gate program. -/
theorem pay_basis (F : Form d) (sym : ∀ i j, F (v i) (v j)=F (v j) (v i))
    (ind : LinearIndepOn ℝ v (Z:Set ℕ)) (hZD : Z⊆D)
    (zeroDiag : ∀ i∈Z, F (v i) (v i)=0) :
    ∃ (q : ℕ) (t : Finset ℝ), q≤min d D.card ∧ t.card≤cost D.card q Z.card ∧
      ∀ i∈D, ∀ j∈D, F (v i) (v j)∈scalars t := by
  classical
  obtain ⟨B,hBD,hZB,hrdim,hcoord⟩ := choose_rows ind hZD
  choose cs hcs using hcoord
  let f (i j : ℕ) : ℝ := if hi : i∈D then if hj : j∈B then cs i hi ⟨j,hj⟩ else 0 else 0
  let C := ((D\B) ×ˢ B).image (fun p => f p.1 p.2)
  let P := ((B×ˢB).filter (fun p => p.1<p.2)).image (fun p => F (v p.1) (v p.2))
  let L := (B\Z).image (fun i => F (v i) (v i))
  let t := C ∪ P ∪ L
  have hC : C.card≤(D.card-B.card)*B.card := by
    exact Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_sdiff_of_subset hBD])
  have hP : P.card≤B.card.choose 2 := Finset.card_image_le.trans Finset.card_product_filter_lt.le
  have hL : L.card≤B.card-Z.card := Finset.card_image_le.trans (Finset.card_sdiff_of_subset hZB).le
  refine ⟨B.card,t,le_min hrdim (Finset.card_le_card hBD),?_,?_⟩
  · exact (Finset.card_union_le ..).trans ((Nat.add_le_add_right (Finset.card_union_le ..) _).trans
      (Nat.add_le_add (Nat.add_le_add hC hP) hL))
  have coord (i) (hi : i∈D) (hnb : i∉B) (b : B) : cs i hi b∈scalars t := by
    apply scalar_recorded
    apply Finset.mem_union_left; apply Finset.mem_union_left
    have he : cs i hi b=f i b := by simp [f,hi,b.property]
    rw [he];exact Finset.mem_image.mpr ⟨(i,b.val),Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hi,hnb⟩,b.property⟩,rfl⟩
  have strict (i j) (hi : i∈B) (hj : j∈B) (hlt : i<j) : F (v i) (v j)∈scalars t := by
    apply scalar_recorded; apply Finset.mem_union_left;apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hlt⟩,rfl⟩
  have base (i j) (hi : i∈B) (hj : j∈B) : F (v i) (v j)∈scalars t := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact strict _ _ hi hj lt
    · by_cases hz : i∈Z
      · rw [zeroDiag _ hz];exact zero_mem _
      apply scalar_recorded;apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hz⟩,rfl⟩
    rw [sym];exact strict _ _ hj hi gt
  have ext1 (i j) (hi : i∈D) (hj : j∈B) : F (v i) (v j)∈scalars t := by
    by_cases hb : i∈B
    · exact base _ _ hb hj
    rw [← hcs i hi, map_sum, LinearMap.sum_apply]
    apply sum_mem; intro b _
    simpa only [map_smul, LinearMap.smul_apply,smul_eq_mul] using
      mul_mem (coord i hi hb b) (base _ _ b.property hj)
  intro i hi j hj
  by_cases hb : j∈B
  · exact ext1 _ _ hi hb
  rw [← hcs j hj, map_sum]
  apply sum_mem; intro b _
  simpa only [map_smul,smul_eq_mul] using mul_mem (coord j hj hb b) (ext1 _ _ hi b.property)

/-- The six-gate prefix has precisely seven positive pivot rows. Two independent
bilinear products therefore cost at most 22 coefficients in total, or 21 when
the top square vanishes. The zero-column branch is included. -/
theorem seven_four {D : Finset ℕ} {v : ℕ → Fin 4 → ℝ}
    (F : Form 4) (sym : ∀ i j, F (v i) (v j)=F (v j) (v i))
    (hn : D.card=7) (cut : Bool) (hcut : cut=true → ∃ h∈D, F (v h) (v h)=0) :
    ∃ t : Finset ℝ, t.card ≤ (if cut then 21 else 22) ∧
      ∀ i∈D, ∀ j∈D, F (v i) (v j)∈scalars t := by
  classical
  cases cut with
  | false =>
    obtain ⟨q,t,hq,hc,hh⟩ := pay_basis (D:=D) (Z:=∅) F sym (by simp)
      (Finset.empty_subset _) (by simp)
    refine ⟨t,hc.trans ?_,hh⟩
    rw [hn] at hq ⊢; simp only [Finset.card_empty]; have hq' : q≤4 := hq.trans (min_le_left ..)
    interval_cases q <;> decide
  | true =>
    obtain ⟨h,hh,hzero⟩ := hcut rfl
    by_cases hv : v h=0
    · obtain ⟨q,t,hq,hc,hpay⟩ := pay_basis (D:=D.erase h) (Z:=∅) F sym (by simp)
        (Finset.empty_subset _) (by simp)
      refine ⟨t,hc.trans ?_,?_⟩
      · rw [Finset.card_erase_of_mem hh,hn]; simp only [Finset.card_empty]
        have hq' : q≤4 := hq.trans (min_le_left ..)
        interval_cases q <;> decide
      intro i hi j hj
      by_cases hi' : i=h
      · rw [hi',hv];simp
      by_cases hj' : j=h
      · rw [hj',hv];simp
      exact hpay i (Finset.mem_erase.mpr ⟨hi',hi⟩) j (Finset.mem_erase.mpr ⟨hj',hj⟩)
    have hind : LinearIndepOn ℝ v (({h}:Finset ℕ):Set ℕ) := by simpa using hv
    obtain ⟨q,t,hq,hc,hpay⟩ := pay_basis (D:=D) (Z:={h}) F sym hind
      (Finset.singleton_subset_iff.mpr hh) (by simpa using hzero)
    refine ⟨t,hc.trans ?_,hpay⟩
    rw [hn];simp only [Finset.card_singleton]
    have hq' : q≤4 := hq.trans (min_le_left ..)
    interval_cases q <;> decide

#print axioms pay_basis
#print axioms seven_four
end
end MF25.ChapterSix.GramCharge
end

-- Special20Rows.lean
section
namespace MF25.ChapterSix.Special20
open Polynomial StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
def piv : Finset ℕ := {0,1,2,4,8,16,20,40}
variable {V : Reg} {e:ℕ→ℝ[X]} {p q:ℝ[X]}
private theorem top_monic (g:GateRows V piv e) {i:ℕ} (hi:i∈piv) : (e i).Monic := by
  change (e i).leadingCoeff=1
  rw [←coeff_natDegree,g.degree hi,g.top hi]
private theorem tail_eight (g:GateRows V piv e) (hp:GateInput V p) (ha:p.natDegree=20):
    (p-(e 20+C (p.coeff 16)*e 16)).natDegree≤8 := by
  let w := p-(e 20+C (p.coeff 16)*e 16)
  change w.natDegree≤8
  have hw : w∈V := V.sub_mem hp.mem (V.add_mem (g.stored 20 (by decide))
     (by simpa only [smul_eq_C_mul] using V.smul_mem (p.coeff 16) (g.stored 16 (by decide))))
  by_contra! high
  have hn : w≠0 := by intro eq;rw [eq,natDegree_zero] at high;omega
  have hi := g.shape w hw hn
  have hh := coeff_natDegree (p:=w)
  have nw : w.coeff w.natDegree ≠0 := hh.trans_ne (leadingCoeff_ne_zero.mpr hn)
  have pos : w.natDegree=16 ∨ w.natDegree=20 ∨ w.natDegree=40 := by
    simp only [piv,Finset.mem_insert,Finset.mem_singleton] at hi
    omega
  have hi16 : 16∈piv := by decide
  have hi20 : 20∈piv := by decide
  have hi40 : 40∈piv := by decide
  have pc : p.coeff 20=1 := ha ▸ hp.monic.coeff_natDegree
  have pz : p.coeff 40=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  apply nw
  rcases pos with h|h|h <;> rw [h]
  all_goals simp only [w,coeff_sub,coeff_add,coeff_C_mul,g.diagonal 16 hi16 16 hi16,
    g.diagonal 20 hi20 16 hi16,g.diagonal 16 hi16 20 hi20,g.diagonal 20 hi20 20 hi20,
    g.diagonal 16 hi16 40 hi40,g.diagonal 20 hi20 40 hi40,pc,pz]; norm_num
private theorem near_head (g:GateRows V piv e) (hp:GateInput V p) (hq:GateInput V q)
    (ha:p.natDegree=20) (hb:q.natDegree=20) :
    (p*q-(e 20+C (p.coeff 16)*e 16)*(e 20+C (q.coeff 16)*e 16)).natDegree≤28 := by
  let P:=e 20+C (p.coeff 16)*e 16
  let Q:=e 20+C (q.coeff 16)*e 16
  have hP : P.natDegree≤20 := natDegree_add_le_of_le (g.bound 20 (by decide))
    ((natDegree_C_mul_le ..).trans ((g.bound 16 (by decide)).trans (by decide : 16 ≤ 20)))
  have id : p*q-P*Q=(p-P)*q+P*(q-Q) := by ring
  change (p*q-P*Q).natDegree≤28
  rw [id]
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_) 
  · exact natDegree_mul_le.trans (by have := tail_eight g hp ha; change (p-P).natDegree≤8 at this;omega)
  · exact natDegree_mul_le.trans (by have := tail_eight g hq hb; change (q-Q).natDegree≤8 at this;omega)
private theorem same_top (g:GateRows V piv e) (hp:GateInput V p) (hq:GateInput V q)
    (ha:p.natDegree=20) (hb:q.natDegree=20) (hz:(rowRemainder piv e (p*q)).natDegree≤28)
    {i:ℕ} (hi:28 < i) : (p*q).coeff i=(e 40).coeff i := by
  have hw := coeff_eq_zero_of_natDegree_lt (hz.trans_lt hi)
  rw [rowRemainder,coeff_sub,sub_eq_zero] at hw
  rw [hw,rowProjection,←lcoeff_apply,map_sum]
  have hm : (p*q).natDegree=40 := by rw [natDegree_mul hp.monic.ne_zero hq.monic.ne_zero,ha,hb]
  have ht : (p*q).coeff 40=1 := hm ▸ (hp.monic.mul hq.monic).coeff_natDegree
  rw [Finset.sum_eq_single 40]
  · simp only [lcoeff_apply,coeff_C_mul,ht,one_mul]
  · intro j hj hne
    have hj' : j≤20 := by simp only [piv,Finset.mem_insert,Finset.mem_singleton] at hj;omega
    rw [lcoeff_apply,coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((g.bound j hj).trans_lt (by omega)),mul_zero]
  · intro hn;exact False.elim (hn (by decide))
/-- The two high equations from the original row after the seventh gate fix
the elementary symmetric functions of both sixteen-pivot coefficients. -/
theorem high_symmetric (g:GateRows V piv e) (hp:GateInput V p) (hq:GateInput V q)
    (ha:p.natDegree=20) (hb:q.natDegree=20) (hz:(rowRemainder piv e (p*q)).natDegree≤28) :
    let A:=e 20; let B:=e 16; let D:=e 40
    let u:=p.coeff 16; let v:=q.coeff 16
    u+v=D.coeff 36-(A*A).coeff 36 ∧
    u*v=D.coeff 32-(A*A).coeff 32-(u+v)*(A*B).coeff 32 := by
  dsimp only
  let A:=e 20; let B:=e 16; let u:=p.coeff 16; let v:=q.coeff 16
  have id : (A+C u*B)*(A+C v*B) = A*A + C (u+v)*(A*B)+C (u*v)*(B*B) := by
    simp only [map_add,map_mul];ring
  have heq (i:ℕ) (hi:28 < i) :
      (e 40).coeff i=(A*A).coeff i+(u+v)*(A*B).coeff i+(u*v)*(B*B).coeff i := by
    have h := coeff_eq_zero_of_natDegree_lt ((near_head g hp hq ha hb).trans_lt hi)
    rw [coeff_sub,sub_eq_zero,same_top g hp hq ha hb hz hi] at h
    rw [h,id,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  have hA : A.Monic := top_monic g (by decide)
  have hB : B.Monic := top_monic g (by decide)
  have hAB : (A*B).natDegree=36 := by rw [natDegree_mul hA.ne_zero hB.ne_zero,g.degree (i:=20) (by decide),g.degree (i:=16) (by decide)]
  have hBB : (B*B).natDegree=32 := by rw [natDegree_mul hB.ne_zero hB.ne_zero,g.degree (i:=16) (by decide)]
  have h1 : (A*B).coeff 36=1 := hAB ▸ (hA.mul hB).coeff_natDegree
  have h2 : (B*B).coeff 32=1 := hBB ▸ (hB.mul hB).coeff_natDegree
  have h3 : (B*B).coeff 36=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have a:=heq 36 (by decide)
  have b:=heq 32 (by decide)
  rw [h1,h3,mul_one,mul_zero,add_zero] at a
  rw [h2,mul_one] at b
  change u+v=_ ∧ u*v=_
  constructor <;> linarith only [a,b]
#print axioms high_symmetric
end
end MF25.ChapterSix.Special20
end

-- GramTail.lean
section
namespace MF25.ChapterSix.GramTail
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.GramCharge
open scoped Polynomial
noncomputable section
def cross (a b : Fin 4 → ℝ) : ℝ := a 0*b 1+a 1*b 0+a 2*b 3+a 3*b 2
def form : Form 4 := LinearMap.mk₂ ℝ cross
  (by intros; simp only [cross,Pi.add_apply]; ring)
  (by intros; simp only [cross,Pi.smul_apply,smul_eq_mul]; ring)
  (by intros; simp only [cross,Pi.add_apply]; ring)
  (by intros; simp only [cross,Pi.smul_apply,smul_eq_mul]; ring)
theorem form_sym (a b : Fin 4 → ℝ) : form a b=form b a := by change cross a b=cross b a; unfold cross;ring

variable {D : Finset ℕ} {e : ℕ → ℝ[X]} {w x y u v f : ℝ[X]} {V : Reg}
def lin (D : Finset ℕ) (e : ℕ → ℝ[X]) (p : ℕ → ℝ) := ∑ i∈D, C (p i)*e i
def mat (D : Finset ℕ) (e : ℕ → ℝ[X]) (g : ℕ → ℕ → ℝ) :=
  ∑ i∈D, ∑ j∈D, C (g i j)*(e i*e j)
theorem mat_add (g h : ℕ → ℕ → ℝ) :
    mat D e (fun i j => g i j + h i j) = mat D e g + mat D e h := by
  simp only [mat,map_add,add_mul,Finset.sum_add_distrib]

theorem mat_prod (a b : ℕ → ℝ) : mat D e (fun i j => a i*b j) = lin D e a*lin D e b := by
  unfold mat lin
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl;intro i _; apply Finset.sum_congr rfl;intro j _;ring

theorem repr_pos (hg : GateRows V D e) (hp : x∈V) (hz : x.coeff 0=0) :
    lin (D.erase 0) e x.coeff = x := by
  classical
  change (∑ i∈D.erase 0, C (x.coeff i)*e i)=x
  have hh := hg.reconstruct hp
  change (∑ i∈D, C (x.coeff i)*e i)=x at hh
  by_cases ha : 0∈D
  · have he := Finset.sum_erase_add D (fun i => C (x.coeff i)*e i) ha
    simpa [hz] using he.trans hh
  simpa [Finset.erase_eq_of_notMem ha] using hh

def vector (x y u v : ℝ[X]) (i : ℕ) : Fin 4 → ℝ := ![x.coeff i,y.coeff i,u.coeff i,v.coeff i]

theorem gram_product (hg : GateRows V D e)
    (hx : x∈V) (hy : y∈V) (hu : u∈V) (hv : v∈V)
    (cx : x.coeff 0=0) (cy : y.coeff 0=0) (cu : u.coeff 0=0) (cv : v.coeff 0=0) :
    mat (D.erase 0) e (fun i j => form (vector x y u v i) (vector x y u v j)) =
      (2:ℝ[X])*(x*y+u*v) := by
  let A := D.erase 0
  change mat A e (fun i j => x.coeff i*y.coeff j + y.coeff i*x.coeff j +
    u.coeff i*v.coeff j + v.coeff i*u.coeff j) = _
  rw [mat_add,mat_add,mat_add,mat_prod,mat_prod,mat_prod,mat_prod]
  dsimp only [A]
  rw [repr_pos hg hx cx,repr_pos hg hy cy,repr_pos hg hu cu,repr_pos hg hv cv];ring

theorem pay_products {s : Finset ℝ} (hg : GateRows V D e) (hr : Recorded s D e) (h0 : 0∈D)
    (hn : D.card=8) {H : ℕ} (hH : H ∈ D) (hall : ∀ i∈D, i≤H)
    (hw : w∈V) (hx : x∈V) (hy : y∈V) (hu : u∈V) (hv : v∈V)
    (cx : x.coeff 0=0) (cy : y.coeff 0=0) (cu : u.coeff 0=0) (cv : v.coeff 0=0)
    (eq : f = w+(x*y+u*v)) (hd : f.natDegree=56) :
    ∃ t : Finset ℝ, Known t f ∧ t.card≤s.card+8+(if 56<H+H then 21 else 22) := by
  classical
  let A := D.erase 0
  have ha : A.card=7 := by rw [Finset.card_erase_of_mem h0,hn]
  let vs := vector x y u v
  let cut := decide (56<H+H)
  have hcut : cut=true → ∃ h∈A, form (vs h) (vs h)=0 := by
    intro hcut
    have hh : 56<H+H := of_decide_eq_true hcut
    refine ⟨H,Finset.mem_erase.mpr ⟨by omega,hH⟩,?_⟩
    have hb := hg.bounded hall
    have hzero := coeff_eq_zero_of_natDegree_lt (show f.natDegree<H+H by omega)
    have hwz := coeff_eq_zero_of_natDegree_lt (show w.natDegree<H+H by have := hb w hw;omega)
    rw [eq,coeff_add,hwz,zero_add,coeff_add,coeff_mul_add_eq_of_natDegree_le (hb x hx) (hb y hy),
      coeff_mul_add_eq_of_natDegree_le (hb u hu) (hb v hv)] at hzero
    change x.coeff H*y.coeff H+y.coeff H*x.coeff H+u.coeff H*v.coeff H+v.coeff H*u.coeff H=0
    nlinarith only [hzero]
  obtain ⟨t,ht,hgval⟩ := seven_four form (v:=vs) (fun i j => form_sym _ _) ha cut hcut
  let t' := recordRows s D w ∪ t
  have hs : s⊆t' := (incl_record ..).trans Finset.subset_union_left
  have htw : Known t' w := ((hr.mono (incl_record ..)).recover hg hw (fun i hi => record_known s w hi)).mono
    Finset.subset_union_left
  have hmat : Known t' (mat A e (fun i j => form (vs i) (vs j))) := by
    apply known_sum;intro i hi;apply known_sum;intro j hj
    exact (((hr _ (Finset.mem_of_mem_erase hi)).mono hs).mul ((hr _ (Finset.mem_of_mem_erase hj)).mono hs)).scale
      (scalars_mono Finset.subset_union_right (hgval _ hi _ hj))
  rw [gram_product hg hx hy hu hv cx cy cu cv] at hmat
  have half : (2:ℝ)⁻¹ ∈ scalars t' := inv_mem (by norm_num)
  have shr := hmat.scale half
  have he : C (2:ℝ)⁻¹ * (2*(x*y+u*v))=x*y+u*v := by
    rw [←mul_assoc,show (2:ℝ[X])=C (2:ℝ) from (map_ofNat C 2).symm,←map_mul,inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  rw [he] at shr
  refine ⟨t',eq ▸ htw.add shr,?_⟩
  have hc := Finset.card_union_le (recordRows s D w) t
  have hc' := record_size s D w
  rw [hn] at hc'
  change t'.card≤_ at hc
  by_cases hz : 56<H+H <;> simp [cut,hz] at ht ⊢ <;> omega

theorem two_last {l : GateWord} {a b z A B Z : ℕ}
    (hist : GateHistory ((A,B,Z)::(a,b,z)::l) V) (hlen : l.length=6)
    (ha : A<z) (hb : B<z)
    (hf : f∈V) (hd : f.natDegree=56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => f.coeff i.val)) :
    57≤MainBudget.total l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22) := by
  classical
  cases hist with
  | @push _ _ P Q _ _ _ prev hP hQ hDP hDQ _ _ _ =>
    obtain ⟨w',hw',r,hr'⟩ := mem_augment.mp hf
    cases prev with
    | @push _ U X Y _ _ _ prior hX hY _ _ _ _ pay =>
      obtain ⟨w,hw,c,hcw⟩ := mem_augment.mp hw'
      obtain ⟨e,s,hg,hr,hk⟩ := (MainBudget.exact_budget prior).1
      obtain ⟨ee,_,hn,_,_⟩ := pay
      have hpu := (RealHistory.pivot_slice_stable hg hn le_sup_left (hDP.trans_lt ha)).mp hP.mem
      have hqu := (RealHistory.pivot_slice_stable hg hn le_sup_left (hDQ.trans_lt hb)).mp hQ.mem
      let D := gatePivots l
      have h₀ : 0∈D := by
        change 0∈gatePivots l
        clear * - l
        induction l with
        | nil => decide
        | cons x l ih => exact Finset.mem_insert_of_mem ih
      have hH : gateHeight D ∈ D := by
        obtain ⟨x,hx,hh⟩ := Finset.exists_mem_eq_sup D ⟨0,h₀⟩ id
        change D.sup id ∈ D
        rw [hh];exact hx
      have hnD : D.card=8 := by rw [show D=gatePivots l from rfl,prior.card,hlen]
      have h₁ : C c*X ∈ U := by simpa only [smul_eq_C_mul] using U.smul_mem c hX.mem
      have h₂ : C r*P ∈ U := by simpa only [smul_eq_C_mul] using U.smul_mem r hpu
      have he : f=w+(C c*X*Y+C r*P*Q) := by
        rw [←hr',←hcw,smul_eq_C_mul,smul_eq_C_mul];ring
      obtain ⟨t,known,size⟩ := pay_products hg hr h₀ hnD hH (fun i hi => Finset.le_sup (f:=id) hi)
        hw h₁ hY.mem h₂ hqu (by simp [hX.vanishes]) hY.vanishes (by simp [hP.vanishes]) hQ.vanishes he hd
      exact (RealHistory.independent_cost hi known).trans (size.trans (Nat.add_le_add_right (Nat.add_le_add_right hk 8) _))

#print axioms two_last
#print axioms gram_product
#print axioms pay_products
end
end MF25.ChapterSix.GramTail
end

-- Special20Algebra.lean
section
namespace MF25.ChapterSix.Special20
open Polynomial StructureCompetition.PencilSelection
open scoped IntermediateField.algebraAdjoinAdjoin Polynomial
noncomputable section
abbrev M := AlgebraicIndependent.matroid ℚ ℝ
theorem in_closure {s : Finset ℝ} {x : ℝ} (hx : x ∈ scalars s) :
    x ∈ M.closure (s : Set ℝ) := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic hx)
theorem quadratic_closes {s : Finset ℝ} {x y:ℝ} (hs : x+y∈scalars s) (hp : x*y∈scalars s) :
    x ∈ M.closure (s:Set ℝ) := by
  let F:=scalars s
  let a:F:=⟨x+y,hs⟩
  let b:F:=⟨x*y,hp⟩
  have h : IsAlgebraic F x := by
    refine ⟨X^2 - C a*X+C b, ?_, ?_⟩
    · intro he
      have hh:=congrArg (fun f:F[X]=>f.coeff 2) he
      simp [coeff_X_pow] at hh
    · simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
      change x^2-(x+y)*x+x*y=0
      ring
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact (Subalgebra.mem_algebraicClosure _ _).mpr (h.restrictScalars (Algebra.adjoin ℚ (s:Set ℝ)))
theorem book {small big t:Finset ℝ} (hc : (big:Set ℝ) ⊆ M.closure (small:Set ℝ)) (h : big ⊆ t) :
    ∃ s:Finset ℝ, (t:Set ℝ) ⊆ M.closure (s:Set ℝ) ∧ s.card ≤ small.card + (t.card-big.card) := by
  let s:=small ∪ (t \ big)
  have hi : small⊆s := Finset.subset_union_left
  refine ⟨s,?_,?_⟩
  · intro x hx
    by_cases hb : x∈big
    · exact M.closure_subset_closure (show (small:Set ℝ)⊆s from hi) (hc hb)
    exact in_closure (scalar_recorded (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hb⟩)))
  exact (Finset.card_union_le ..).trans (by rw [Finset.card_sdiff_of_subset h])
theorem independent_cost {small big:Finset ℝ} {p:ℝ[X]} {n:ℕ}
    (hc:(big:Set ℝ)⊆M.closure (small:Set ℝ)) (hf:Known big p)
    (hi:AlgebraicIndependent ℚ (fun j:Fin n=>p.coeff j.val)) : n ≤ small.card := by
  let v (j:Fin n):=p.coeff j.val
  have hv : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (small:Set ℝ) := by
    rintro _ ⟨j,rfl⟩
    exact M.closure_subset_closure_of_subset_closure hc (in_closure (hf j.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb
#print axioms quadratic_closes
#print axioms independent_cost
end
end MF25.ChapterSix.Special20
end

-- Table56Sieve.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
open scoped Polynomial
def stepSet (r : ℕ) (D : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  if r=0 ∧ 56∉D then {56} else if a+b∈D then Finset.range (a+b) else {a+b}
theorem step_mem {D a b z r} (hm : Move D a b z) (h₀ : r=0 → 56∈insert z D) :
    z∈stepSet r D a b := by
  obtain ⟨_,_,_,_,hz,hb,ht,_⟩ := hm
  unfold stepSet;split
  next h => exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (h₀ h.1)).resolve_right h.2).symm
  split
  next hh => exact Finset.mem_range.mpr (lt_of_le_of_ne hb (fun he=>hz (he.symm ▸ hh)))
  next hh => exact Finset.mem_singleton.mpr (ht.resolve_right hh)

def gatesPossible : GateWord → Bool
  | [] => true
  | (a,b,z)::l => decide (candidate (second (gatePivots l) a b) z) && gatesPossible l

theorem gp_of_legal {l : GateWord} (h : legal l) : gatesPossible l=true := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rcases g with ⟨a,b,z⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (admit_shape h.2),ih h.1⟩

def lastBound : GateWord → Prop
  | (A,B,_)::(_,_,z)::l => A<z → B<z →
       57≤cash l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)
  | _ => True
instance (l : GateWord) : Decidable (lastBound l) := by cases l with
  | nil => exact isTrue trivial
  | cons g l =>
    cases l with
    | nil => exact isTrue trivial
    | cons j l => rcases g with ⟨a,b,z⟩;rcases j with ⟨x,y,w⟩;unfold lastBound;infer_instance

def endOK (S : Finset GateWord) (l : GateWord) : Prop :=
  l∈S ∨ ¬(56∈gatePivots l ∧
    57≤gateSpent l+((gatePivots l).filter fun i=>i≤56).card ∧
    gatesPossible l=true ∧ lastBound l ∧
    57≤cash l+((gatePivots l).filter fun i=>i≤56).card)
instance (S : Finset GateWord) (l : GateWord) : Decidable (endOK S l) := by unfold endOK;infer_instance
instance (l : GateWord) (r : ℕ) : Decidable (Room56 l r) := by unfold Room56; infer_instance
def sieve (S : Finset GateWord) : ℕ → GateWord → Bool
  | 0,l => decide (endOK S l)
  | r+1,l => decide (∀ a∈gatePivots l, ∀ b∈gatePivots l, 0<b → b≤a →
    ∀ z∈stepSet r (gatePivots l) a b, (r=0 → z≤56) →
    DropTest (gatePivots l) a b z → Room56 ((a,b,z)::l) r → sieve S r ((a,b,z)::l)=true)

theorem reaches {l : GateWord} {V : Reg} (h : GateHistory l V) {S : Finset GateWord}
    {r : ℕ} (whole : sieve S 8 []=true) (len : r+l.length=8) (room : Room56 l r)
    (end₀ : r=0 → 56∈gatePivots l)
    (last : r=0 → ∀ a b z l', l=(a,b,z)::l' → z≤56) :
    sieve S r l=true := by
  induction h generalizing r with
  | start => rw [List.length_nil,Nat.add_zero] at len;exact len.symm ▸ whole
  | push pv _ _ _ _ _ hm _ ih =>
    rw [List.length_cons] at len
    have prior := ih (r:=r+1) (by omega) (pre_room pv hm room)
      (by intro hz;omega) (by intro hz;omega)
    rw [sieve,decide_eq_true_eq] at prior
    exact prior _ hm.1 _ hm.2.1 hm.2.2.1 hm.2.2.2.1 _ (step_mem hm end₀)
      (fun hz=>last hz _ _ _ _ rfl) hm.2.2.2.2 room

theorem complete {V : Reg} {p : ℝ[X]} (hist : Program initial 8 V) (hp:p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val))
    {S : Finset GateWord} (whole : sieve S 8 []=true) :
    ∃ l∈S, GateHistory l V := by
  obtain ⟨a,b,z,l,h,hlen,hz,hr,hpiv,weak⟩ := original_program_history56 hist hp hd hi
  have re := reaches h (r:=0) whole (by simp [hlen]) hr (fun _=>hpiv) (by
    intro _ _ _ _ _ eq;cases eq;exact hz)
  rw [sieve,decide_eq_true_eq] at re
  rcases re with mem|impos
  · exact ⟨_,mem,h⟩
  exfalso;apply impos
  obtain ⟨fund,leg⟩ := (exact_budget h)
  refine ⟨hpiv,weak,gp_of_legal leg,?_,?_⟩
  · cases l with
    | nil => simp at hlen
    | cons g ll =>
      obtain ⟨u,v,w⟩:=g
      change a<w → b<w → 57≤cash ll+8+_
      rw [cash_eq]
      exact fun hu hv=> GramTail.two_last h (by simp at hlen;omega) hu hv hp hd hi
  rw [cash_eq]
  exact (actual_end_test fund hp hd (by decide) hi).2
#print axioms complete
end MF25.ChapterSix.Table56
end

-- TripleSquareTail.lean
section
namespace MF25.ChapterSix.GramTail
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget
open scoped Polynomial
noncomputable section
set_option maxRecDepth 16384
def fiveDoubles : GateWord := [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]
def threeSquares : GateWord := [(32,32,56),(32,32,48),(32,32,64)]++fiveDoubles

theorem erase_three_squares {V : Reg} (hist : GateHistory threeSquares V) {p : ℝ[X]} (hp : p∈V) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val) := by
  intro hi
  change GateHistory ((32,32,56)::(32,32,48)::(32,32,64)::fiveDoubles) V at hist
  cases hist with
  | @push _ _ x₃ y₃ _ _ _ pv₃ hx₃ hy₃ dx₃ dy₃ _ _ _ =>
    cases pv₃ with
    | @push _ _ x₂ y₂ _ _ _ pv₂ hx₂ hy₂ dx₂ dy₂ _ _ pay₂ =>
      cases pv₂ with
      | @push _ U x₁ y₁ _ _ _ base hx₁ hy₁ dx₁ dy₁ _ _ pay₁ =>
        obtain ⟨e,s,hg,hr,hk⟩ := base.funded
        obtain ⟨ee,_,hg₁,_,_⟩ := pay₁
        obtain ⟨eee,_,hg₂,_,_⟩ := pay₂
        let D := gatePivots fiveDoubles
        let W := hull ⊥ (family D e 32 32)
        have hU : U ≤ W := old_le hg
        have same₁ {f : ℝ[X]} (h : GateInput (augment U (x₁*y₁)) f) (hd : f.natDegree=32) :
            GateInput U f := ⟨(RealHistory.pivot_slice_stable hg hg₁ le_sup_left (hd.trans_lt (by decide))).mp h.mem,
              h.monic,h.positive,h.vanishes⟩
        have same₂ {f : ℝ[X]} (h : GateInput (augment (augment U (x₁*y₁)) (x₂*y₂)) f)
            (hd : f.natDegree=32) : GateInput U f := same₁
              ⟨(RealHistory.pivot_slice_stable hg₁ hg₂ le_sup_left (hd.trans_lt (by decide))).mp h.mem,
                h.monic,h.positive,h.vanishes⟩ hd
        have all : augment (augment (augment U (x₁*y₁)) (x₂*y₂)) (x₃*y₃) ≤ W := by
          apply augment_le
          · apply augment_le
            · exact augment_le hU (in_product hg hx₁ hy₁ dx₁ dy₁ le_rfl)
            exact in_product hg (same₁ hx₂ dx₂) (same₁ hy₂ dy₂) dx₂ dy₂ le_rfl
          exact in_product hg (same₂ hx₃ dx₃) (same₂ hy₃ dy₃) dx₃ dy₃ le_rfl
        obtain ⟨J,r,_,H,R,hnum⟩ := extend blank (s:=s) (L:=family D e 32 32) (by simp [Recorded])
          (family_recorded hr)
        have hf := (R.mono (incl_record s J p)).recover H (all hp) (fun i hi => record_known s p hi)
        have cost := (RealHistory.independent_cost hi hf).trans (record_size ..)
        have card : D.card + (pairRows D 32 32).card = 28 := by decide +kernel
        have cap : gateSpent fiveDoubles ≤ 28 := by decide +kernel
        simp only [family,List.length_append,List.length_map,Finset.length_toList,Finset.card_empty,zero_add] at hnum
        omega

#print axioms erase_three_squares
end
end MF25.ChapterSix.GramTail
end

-- Special20History.lean
section
namespace MF25.ChapterSix.Special20
open Polynomial StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
def low : Finset ℕ:={1,2,4,8}
def word6 : GateWord := [(20,20,40),(16,4,20),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]
def word7 : GateWord := (20,20,28)::word6
def word8 : GateWord := (28,28,56)::word7
private theorem cap6 : gateSpent word6 ≤ 26 := by decide +kernel
private theorem hpiv : gatePivots word6=piv := by decide
private theorem small_input {V:Reg} {e:ℕ→ℝ[X]} {p:ℝ[X]} {s t:Finset ℝ}
    (g:GateRows V piv e) (r:Recorded s piv e) (h:GateInput V p) (hd:p.natDegree=20)
    (hs:s⊆t) (hr:∀j∈low,p.coeff j∈t) (h16:p.coeff 16∈t) : Known t p := by
  apply (r.operand g h).mono
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact hs hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  rw [hd] at hi
  have hh : i∈insert 16 low := by
    have eq : lowInputs piv 20=insert 16 low := by decide
    simpa only [eq] using hi
  rcases Finset.mem_insert.mp hh with rfl|h'
  · exact h16
  exact hr _ h'
private theorem step_degree {V : Reg} {D : Finset ℕ} {p:ℝ[X]} {e:ℕ→ℝ[X]} {z k:ℕ}
    (g:GateRows V D e) (hn:p∉V) (pay:Funded (augment V p) (insert z D) k):
    (rowRemainder D e p).natDegree=z := by
  obtain ⟨f,_,gf,_,_⟩:=pay
  have hm : rowRemainder D e p ∈ augment V p :=
    (augment V p).sub_mem (new_mem V p) (old_mem (g.proj_mem p))
  obtain ⟨hz,hd⟩:=g.enter hn
  exact (Finset.mem_insert.mp (gf.shape _ hm hz)).resolve_right hd
def Bound (V : Reg) (D:Finset ℕ) (k:ℕ) := ∃ (e:ℕ→ℝ[X]) (s t:Finset ℝ),
  GateRows V D e ∧ Recorded t D e ∧ (t:Set ℝ)⊆M.closure (s:Set ℝ) ∧ s.card ≤ k
private theorem seven {V:Reg} (h:GateHistory word7 V) : Bound V (insert 28 piv) 34 := by
  cases h with
  | @push _ V p q _ _ _ prev hp hq ha hb hn _ pay =>
    obtain ⟨e,s,g,r,cc⟩:=prev.funded
    change Funded _ (insert 28 (gatePivots word6)) _ at pay
    rw [hpiv] at pay g r
    have hz:=step_degree g hn pay
    obtain ⟨hg,hh⟩:=high_symmetric g hp hq ha hb hz.le
    have e20:=r 20 (by decide); have e16:=r 16 (by decide); have e40:=r 40 (by decide)
    have hs : p.coeff 16+q.coeff 16∈scalars s := hg ▸ (scalars s).sub_mem (e40 36) (e20.mul e20 36)
    have hm : p.coeff 16*q.coeff 16∈scalars s := hh ▸ (scalars s).sub_mem
      ((scalars s).sub_mem (e40 32) (e20.mul e20 32)) ((scalars s).mul_mem hs (e20.mul e16 32))
    let u:=recordRows s low p
    let c:=recordRows u low q
    let t:=insert (p.coeff 16) (insert (q.coeff 16) c)
    have su : s⊆u := incl_record ..
    have uc : u⊆c := incl_record ..
    have ct : c⊆t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have st:= (su.trans uc).trans ct
    have rp : Known t p := small_input g r hp ha st
      (fun _ hj => ct (uc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))) (Finset.mem_insert_self ..)
    have rq : Known t q := small_input g r hq hb st
      (fun _ hj => ct (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨_,_,_,_,gn⟩:=g.new_column hn
    rw [hz] at gn
    refine ⟨_,c,t,gn,(r.mono st).with_column ((r.mono st).pay_product (rp.mul rq)) _,?_,?_⟩
    · intro x hx
      change x∈insert (p.coeff 16) (insert (q.coeff 16) c) at hx
      rcases Finset.mem_insert.mp hx with h|h
      · exact h ▸ M.closure_subset_closure (show (s:Set ℝ)⊆c from su.trans uc) (quadratic_closes hs hm)
      rcases Finset.mem_insert.mp h with h|h
      · have hs':q.coeff 16+p.coeff 16∈scalars s := by rwa [add_comm]
        have hm':q.coeff 16*p.coeff 16∈scalars s := by rwa [mul_comm]
        exact h ▸ M.closure_subset_closure (show (s:Set ℝ)⊆c from su.trans uc) (quadratic_closes hs' hm')
      exact in_closure (scalar_recorded h)
    have h1:=record_size s low p; have h2:=record_size u low q
    have hl : low.card=4 := by decide
    have h6:=cap6
    change s.card ≤ gateSpent word6 at cc
    change u.card≤_ at h1;change c.card≤_ at h2
    omega
theorem special_terminal {V:Reg} {f:ℝ[X]} (h:GateHistory word8 V) (hf:f∈V) :
    ¬ AlgebraicIndependent ℚ (fun j:Fin 57=>f.coeff j.val) := by
  cases h with
  | @push _ V p q _ _ _ prev hp hq ha hb hn _ pay =>
    obtain ⟨e,s,t,g,r,ct,cs⟩:=seven prev
    change Funded _ (insert 56 (insert 28 (gatePivots word6))) _ at pay
    rw [hpiv] at pay
    have hz:=step_degree g hn pay
    obtain ⟨u,tu,hu,cu⟩:=r.product g hp hq
    rw [ha,hb] at cu
    have hd : (lowInputs (insert 28 piv) 28).card=6 := by decide
    obtain ⟨_,_,_,_,gn⟩:=g.new_column hn
    rw [hz] at gn
    have rn:=(r.mono tu).with_column ((r.mono tu).pay_product hu) 56
    let d:=insert 56 (insert 28 piv)
    let w:=recordRows u d f
    have uw : u⊆w := incl_record ..
    have fw:Known w f := (rn.mono uw).recover gn hf (fun _ hj=>record_known u f hj)
    obtain ⟨v,hw,cv⟩:=book ct (tu.trans uw)
    have dc:d.card=10 := by decide
    have cw:w.card≤u.card+d.card:=record_size ..
    intro hi; have hk:=independent_cost hw fw hi
    omega
#print axioms special_terminal
end
end MF25.ChapterSix.Special20
end

-- KernelSieve.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget MF25.ChapterSix.PackedSupport MF25.ChapterSix.LowColumns MF25.ChapterSix.RealHistory
def coeffSort (m : Multiset Nat) : List Nat :=
  Quot.liftOn m (List.insertionSort (·≤·)) (fun x y h => by
    rw [← List.mergeSort_eq_insertionSort (·≤·), ←List.mergeSort_eq_insertionSort (·≤·)]
    exact congrArg (fun v : Multiset ℕ => v.sort (·≤·)) (Quot.sound h))
theorem sortK (m : Multiset Nat) : coeffSort m=m.sort := by
  induction m using Quot.ind with
  | _ l => exact (List.mergeSort_eq_insertionSort (·≤·) l).symm
def firstK (D : Finset ℕ) (a b : ℕ) :=
  coeffSort (D.val+(pairRows D a b).val.map pairSum)
def secondK (D : Finset ℕ) (a b : ℕ) := 0::1::coeffSort ((allPairs D a b).val.map pairSum)
theorem fK (D a b) : firstK D a b=first D a b := sortK _
theorem sK (D a b) : secondK D a b=second D a b := by simp only [secondK,second,sortK]
def fee56K (D : Finset ℕ) (a b z : ℕ) :=
  finalFee (firstK D a b) (secondK D a b) (D.card+1+(highRows D a b z).card) (best D a b z z)
def cashK : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => cashK l + fee56K (gatePivots l) a b z
theorem cashK_eq : ∀ l, cashK l=cash l
  | [] => rfl
  | (a,b,z)::l => by simp only [cashK,cash,fee56K,fee56,cashK_eq l,fK,sK]
def gpK : GateWord → Bool
  | [] => true
  | (a,b,z)::l => decide (candidate (secondK (gatePivots l) a b) z) && gpK l
theorem gpK_eq : ∀ l, gpK l=gatesPossible l
  | [] => rfl
  | (a,b,z)::l => by simp only [gpK,gatesPossible,gpK_eq l,sK]
def lastK : GateWord → Prop
  | (A,B,_)::(_,_,z)::l => A<z → B<z →
       57≤cashK l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)
  | _ => True
instance (l : GateWord) : Decidable (lastK l) := by cases l with
  | nil => exact isTrue trivial
  | cons g l =>
    cases l with
    | nil => exact isTrue trivial
    | cons j l => rcases g with ⟨a,b,z⟩;rcases j with ⟨x,y,w⟩;unfold lastK;infer_instance
theorem lastK_eq : ∀ l, lastK l=lastBound l
  | [] => rfl
  | [_] => rfl
  | (_,_,_)::(_,_,_)::l => by simp only [lastK,lastBound,cashK_eq]
def endK (S : Finset GateWord) (l : GateWord) : Prop :=
  l∈S ∨ ¬(56∈gatePivots l ∧ 57≤gateSpent l+((gatePivots l).filter fun i=>i≤56).card ∧
    gpK l=true ∧ lastK l ∧ 57≤cashK l+((gatePivots l).filter fun i=>i≤56).card)
instance (S : Finset GateWord) (l : GateWord) : Decidable (endK S l) := by unfold endK;infer_instance
theorem endK_eq (S l) : endK S l=endOK S l := by simp only [endK,endOK,gpK_eq,lastK_eq,cashK_eq]
def sieveK (S : Finset GateWord) : ℕ → GateWord → Bool
  | 0,l => decide (endK S l)
  | r+1,l => decide (∀ a∈gatePivots l, ∀ b∈gatePivots l, 0<b → b≤a →
    ∀ z∈stepSet r (gatePivots l) a b, (r=0 → z≤56) →
    DropTest (gatePivots l) a b z → Room56 ((a,b,z)::l) r → sieveK S r ((a,b,z)::l)=true)
theorem sieveK_eq (S : Finset GateWord) : ∀ r l, sieveK S r l=sieve S r l
  | 0,l => by simp only [sieveK,sieve,endK_eq]
  | r+1,l => by simp only [sieveK,sieve,sieveK_eq S r]
#print axioms sieveK_eq
end MF25.ChapterSix.Table56
end
