import MainBudget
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
