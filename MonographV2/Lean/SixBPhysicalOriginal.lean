import SixJDPhysicalBridge
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sixHvec (v z:ℝ):Fin 9→ℝ:=![0,0,0,z,0,v,1,0,1]
def sixLvec (d e:ℝ):Fin 5→ℝ:=![0,e,d,0,1]
def sixTvec (tau kap v z d e lam A B:ℝ):Fin 13→ℝ:=
  ![B*e*kap,0,kap*z*e+B*e*tau,
    A*e+B*d-hscalar d e v z*lam,
    tau*z*e+kap*v*e+A*d,z*d+B,tau*v*e+A,
    z+v*d+e,d,v+e,1+d,0,1]

theorem decode_sixHvec (Z U:P) (v z:ℝ):
    decodeSlots Z U (sixHvec v z)=Hpoly Z U v z:=by
  unfold decodeSlots sixHvec Hpoly
  norm_num [Fin.sum_univ_succ,slotBasis,smul_eq_C_mul]
  ring

theorem decode_sixLvec (Z U:P) (d e:ℝ):
    decodeSlots Z U (sixLvec d e)=Lpoly Z U d e:=by
  unfold decodeSlots sixLvec Lpoly
  norm_num [Fin.sum_univ_succ,slotBasis,smul_eq_C_mul]
  ring

theorem decode_sixTvec (Z U:P) (tau kap v z d e lam A B:ℝ)
    (hu:U^2=tau•Z+kap•(1:P)):
    decodeSlots Z U (sixTvec tau kap v z d e lam A B)=Tpoly Z U v z d e lam A B:=by
  have hu' : U*U=C tau*Z+C kap:=by
    simpa [pow_two,smul_eq_C_mul] using hu
  unfold decodeSlots sixTvec Tpoly Lpoly Hpoly
  norm_num [Fin.sum_univ_succ,slotBasis,smul_eq_C_mul,map_mul,map_add,map_sub]
  -- The only U*U terms come from H*L and B*(L*U).
  -- Subtract their exact common coefficient times the already-proved
  -- translated relation, then normalize in the polynomial ring.
  linear_combination -(C e*(C v*Z^2+C z*Z+C B))*hu'

def sixGvec (T:Fin 13→ℝ) (H:Fin 9→ℝ) (gh n4 n2 n1 n0:ℝ):Fin 13→ℝ :=
  Function.update (Function.update (Function.update (Function.update (T+gh•padSlots (m:=13) H) (0:Fin 13) n0)
    (1:Fin 13) n1) (2:Fin 13) n2) (4:Fin 13) n4

theorem sixG_mem (Z U:P) (T:Fin 13→ℝ) (H:Fin 9→ℝ) (gh n4 n2 n1 n0:ℝ):
    decodeSlots Z U (sixGvec T H gh n4 n2 n1 n0)∈
      extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T) := by
  let V:=extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T)
  have hT:decodeSlots Z U T∈V:=extend_new _ _
  have hH:decodeSlots Z U H∈V:=extend_old (extend_new _ _)
  have h:decodeSlots Z U (T+gh•padSlots (m:=13) H)∈V:=by
    rw [decodeSlots_add,decodeSlots_smul,decode_padSlots (by decide:9≤13)]
    exact V.add_mem hT (V.smul_mem gh hH)
  unfold sixGvec
  apply six_free_update_mem Z U _ _ _ _ _ (by norm_num [freeSlot])
  apply six_free_update_mem Z U _ _ _ _ _ (by norm_num [freeSlot])
  apply six_free_update_mem Z U _ _ _ _ _ (by norm_num [freeSlot])
  apply six_free_update_mem Z U _ _ _ _ _ (by norm_num [freeSlot])
  exact h

def sixG_actual (tau kap v z d e lam A B gh n4 n2 n1 n0:ℝ):Fin 13→ℝ :=
  sixGvec (sixTvec tau kap v z d e lam A B) (sixHvec v z) gh n4 n2 n1 n0

theorem sixG_top (tau kap v z e lam A B gh n4 n2 n1 n0:ℝ):
    let G:=sixG_actual tau kap v z (-3/2) e lam A B gh n4 n2 n1 n0
    G 12=1 ∧ G 11=0 ∧ G 10= -1/2 ∧ G 9=v+e ∧ G 7=z-3*v/2+e:=by
  simp only [sixG_actual,sixGvec,Function.update_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,padSlots]
  norm_num [sixTvec,sixHvec]
  ring

theorem sixJD_actual_top (tau kap v z e lam A B q s:ℝ) (F:Fin 21→ℝ):
    let R:=sixJD tau kap F (sixTvec tau kap v z (-3/2) e lam A B) (sixHvec v z) (sixLvec (-3/2) e) q s
    R.J 12=1 ∧ R.J 11=0 ∧ R.J 10= -1/2 ∧ R.J 9=v+e ∧ R.J 7=z-3*v/2+e ∧
    R.D 8=1 ∧ R.D 7=0 ∧ R.D 6=1 ∧ R.D 5=v ∧ R.D 3=z:=by
  simp only [sixJD,Function.update_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,padSlots]
  norm_num [sixTvec,sixHvec,sixLvec]
  ring

/-- All twelve original residual equations imply legal six-product
real polynomial output. The original d,e,z, A,B and gh formulae are
literal; this theorem doesn't use a numerical solution or h≠0. -/
theorem sixB_physical_original (R c γ g r6 n4 n2 n0 lam s q v r5 n1 xi:ℝ)
    (Y:Fin 33→ℝ) (hy32:Y 32=1) (hy31:Y 31=0) (hy30:Y 30=0) (hy29:Y 29=1) (hy27:Y 27=xi)
    (heq:
      let tau:=γ^2*R^3; let kap:= -c*γ^2*R^4
      let d:ℝ:= -3/2; let e:ℝ:=(1-3*v)/2; let z:=v+xi/3-e
      let gh:=g-d; let A:=r6-tau*v*e-gh; let B:=r5-z*d-gh*v
      let H:=sixHvec v z; let L:=sixLvec d e
      let T:=sixTvec tau kap v z d e lam A B
      let G:=sixGvec T H gh n4 n2 n1 n0
      let F:=sixQuot tau kap Y G
      let W:=sixW tau kap Y F G
      let JDR:=sixJD tau kap F T H L q s
      (∀ k:Fin 34,sixWActive k.val→W k=sixW_A W*padSlots T k+sixW_C W T*padSlots H k) ∧
      (∀ k:Fin 22,sixJDActive k.val→padSlots F k-slotConvolution tau kap JDR.J JDR.D k=
        JDR.w*padSlots T k+JDR.wh*padSlots H k)) :
    Computes (inputs ℝ) 6 (decodeSlots (evenGenerator R c) (oddGenerator R γ) Y) := by
  let Z:=evenGenerator R c
  let U:=oddGenerator R γ
  let tau:=γ^2*R^3; let kap:= -c*γ^2*R^4
  let d:ℝ:= -3/2; let e:ℝ:=(1-3*v)/2; let z:=v+xi/3-e
  let gh:=g-d; let A:=r6-tau*v*e-gh; let B:=r5-z*d-gh*v
  let H:=sixHvec v z; let L:=sixLvec d e; let T:=sixTvec tau kap v z d e lam A B
  let G:=sixGvec T H gh n4 n2 n1 n0
  let F:=sixQuot tau kap Y G
  let JDR:=sixJD tau kap F T H L q s
  have hu:U^2=tau•Z+kap•(1:P):=u_sq_relation R c γ
  have hH:decodeSlots Z U H=Hpoly Z U v z:=decode_sixHvec Z U v z
  have hL:decodeSlots Z U L=Lpoly Z U d e:=decode_sixLvec Z U d e
  have hT:decodeSlots Z U T=Tpoly Z U v z d e lam A B:=decode_sixTvec Z U tau kap v z d e lam A B hu
  have hLmem:decodeSlots Z U L∈freeSpan Z U:=by
    rw [hL]; unfold Lpoly
    exact Submodule.add_mem _ (Submodule.add_mem _ (freeZ2 Z U) (Submodule.smul_mem _ _ (freeZ Z U))) (Submodule.smul_mem _ _ (freeU Z U))
  have hGtop:G 12=1 ∧ G 11=0 ∧ G 10= -1/2 ∧ G 9=v+e ∧ G 7=z-3*v/2+e:=
    sixG_top tau kap v z e lam A B gh n4 n2 n1 n0
  obtain ⟨g12,g11,g10,g9,g7⟩:=hGtop
  have hF:=sixQuot_top_five tau kap v e z xi Y G hy32 hy31 hy30 hy29 hy27 g12 g11 g10 g9 g7
  have hJDtop:=sixJD_actual_top tau kap v z e lam A B q s F
  obtain ⟨j12,j11,j10,j9,j7,d8,d7,d6,d5,d3⟩:=hJDtop
  have hJD:=sixJD_top_five tau kap v e z JDR.J JDR.D j12 j11 j10 j9 j7 d8 d7 d6 d5 d3
  have hhigh:=sixJD_high_matches tau kap v e z xi F JDR.J JDR.D rfl rfl hF hJD
  have ht:T 12=1:=rfl
  have hh:H 8=1:=rfl
  have hWmem:=sixW_mem_original Z U tau kap Y G T H hu g12 ht hh heq.1
  have hFmem:=sixJD_mem_original Z U tau kap F T H L q s hu ht hh hhigh heq.2
  obtain ⟨hJmem,hDmem⟩:=sixJD_members Z U tau kap F T H L q s hLmem
  have hGmem:=sixG_mem Z U T H gh n4 n2 n1 n0
  rw [hH,hT] at hWmem hFmem hJmem hDmem hGmem
  exact six_physical_recovery R c γ v z d e lam A B
    (decodeSlots Z U JDR.J) (decodeSlots Z U JDR.D) (decodeSlots Z U F) (decodeSlots Z U G) (decodeSlots Z U Y)
    hJmem hDmem hGmem hFmem hWmem

#print axioms sixB_physical_original
end
end ChapterSixVolume
