import ReversePhysicalBasis
import RestoredHistories56
namespace MF25.ChapterSix.PhysicalWord
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
abbrev RealRows := ℕ→ℝ[X]
def ordinary : GateWord→Bool
| [] => true
| (a,b,z)::l => ordinary l && decide (z=a+b)
def simpleRows : GateWord→Bool
| [] => true
| (a,b,z)::l => simpleRows l && decide (z=a+b ∨
    (ordinary l=true ∧ a+b∈gatePivots l ∧ ∀ i∈gatePivots l, z < i → a+b ≤ i))
theorem listed_simple : ∀ l∈listed32, simpleRows l=true := by decide +kernel
def firstRows : RealRows := fun n=> if n=0 then 1 else X
def head (D:Finset ℕ) (r:RealRows) (a:ℕ) (A:ℕ→ℝ) := r a+combination D r a A
def nextRaw (D:Finset ℕ) (r:RealRows) (a b z:ℕ) (A B:ℕ→ℝ) :=
  let u:=head D r a A*head D r b B
  if z=a+b then u else u-r (a+b)
/-- The freely chosen input coordinates are real and the only possible correction
is precisely one subtraction of the actual previously stored product. -/
inductive Assigned : GateWord → RealRows → Prop
 | start : Assigned [] firstRows
 | step {l r} (hist:Assigned l r) (a b z:ℕ) (A B:ℕ→ℝ) :
     Assigned ((a,b,z)::l) (Function.update r z (nextRaw (gatePivots l) r a b z A B))
def represents (V:Reg) (D:Finset ℕ) (r:RealRows) :=
  ∀ i∈D, r i∈V ∧ r i≠0 ∧ (r i).natDegree=i
theorem cap_comb {D r V} (s:represents V D r) {a:ℕ} (ha:0<a) (A:ℕ→ℝ) :
    (combination D r a A).natDegree<a := by
  unfold combination
  apply lt_of_le_of_lt (b:=a-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  obtain ⟨hm,le⟩:=Finset.mem_filter.mp hi
  exact (natDegree_C_mul_le ..).trans ((s i hm).2.2.trans_le (by omega))
theorem head_at {D r V} (s:represents V D r) {a} (ha:a∈D) (pos:0<a) (A:ℕ→ℝ) :
    (head D r a A).natDegree=a :=
  (natDegree_add_eq_left_of_natDegree_lt ((cap_comb s pos A).trans_eq (s a ha).2.2.symm)).trans
    (s a ha).2.2
theorem monic_head {D r V} (s:represents V D r) {a} (ha:a∈D) (pos:0<a)
    (ma:(r a).Monic) (A:ℕ→ℝ) : (head D r a A).Monic :=
  ma.add_of_left (degree_lt_degree ((cap_comb s pos A).trans_eq (s a ha).2.2.symm))
theorem representation {l V} (hh:GateHistory l V) (ok:simpleRows l=true) :
    ∃ r, Assigned l r ∧ represents V (gatePivots l) r ∧
      (ordinary l=true → ∀i∈gatePivots l,(r i).Monic) := by
  induction hh with
  | start =>
    refine ⟨firstRows,.start,?_,?_⟩
    · intro i hi
      simp only [gatePivots,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨initial_one,one_ne_zero,natDegree_one⟩
      · exact ⟨initial_X,X_ne_zero,natDegree_X⟩
    · intro _ i hi
      simp only [gatePivots,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact monic_one
      · exact monic_X
  | @push l V p q a b z prev hp hq ha hb illegal rule pay ih =>
    obtain ⟨prior,step⟩ := Bool.and_eq_true_iff.mp ok
    rw [decide_eq_true_eq] at step
    obtain ⟨r,assigned,cols,oldMonic⟩:=ih prior
    let D:=gatePivots l
    obtain ⟨e,_,ge,_⟩:=prev.funded
    obtain ⟨f,_,gf,_⟩:=pay
    obtain ⟨A,B,eq⟩:=raw_product_lift ge cols hp.mem hq.mem hp.monic.ne_zero hq.monic.ne_zero
    rw [ha,hb] at eq
    let W:=augment V (p*q)
    let u:=head D r a A*head D r b B
    let w:=nextRaw D r a b z A B
    change W=augment V u at eq
    have hu:u∈W := eq ▸ new_mem _ _
    have nu:u∉V := by
      intro inV
      have le:W≤V := eq ▸ augment_le le_rfl inV
      exact illegal (le (new_mem _ _))
    obtain ⟨ia,ib,pb,ba,drop⟩:=rule
    have da := head_at cols ia (pb.trans_le ba) A
    have db := head_at cols ib pb B
    have na : head D r a A≠0 := by intro h;rw [h,natDegree_zero] at da;omega
    have nb : head D r b B≠0 := by intro h;rw [h,natDegree_zero] at db;omega
    have du : u.natDegree=a+b := (natDegree_mul na nb).trans (congrArg₂ (·+·) da db)
    have mu (before:ordinary l=true) : u.Monic :=
      (monic_head cols ia (pb.trans_le ba) (oldMonic before a ia) A).mul
        (monic_head cols ib pb (oldMonic before b ib) B)
    have out : w∈W ∧ w∉V ∧ w.natDegree=z := by
      rcases step with reg|⟨before,top,gap⟩
      · simpa [w,nextRaw,u,reg] using (And.intro hu (And.intro nu du))
      · by_cases reg:z=a+b
        · simpa [w,nextRaw,u,reg] using (And.intro hu (And.intro nu du))
        have wt : w=u-r (a+b) := ite_eq_right reg
        obtain ⟨rt,rn,dr⟩:=cols (a+b) top
        have wm : w∈W := wt ▸ W.sub_mem hu (old_mem rt)
        have wn : w∉V := by intro h;apply nu;simpa only [wt,sub_add_cancel] using V.add_mem h rt
        have nz : w≠0 := fun he=> wn (by rw [he];exact V.zero_mem)
        have un := (mu before).ne_zero
        have gd : u.degree=(r (a+b)).degree := by
          rw [degree_eq_natDegree un,degree_eq_natDegree rn,du,dr]
        have dg:=degree_sub_lt_left gd un ((mu before).trans (oldMonic before _ top).symm)
        rw [←wt] at dg
        exact ⟨wm,wn,cancellation_exact ge gf le_sup_left wm wn
          ((natDegree_lt_natDegree nz dg).trans_eq du) gap⟩
    obtain ⟨mw,nw,dw⟩:=out
    refine ⟨Function.update r z w,assigned.step a b z A B,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]
        exact ⟨mw,fun he=>nw (by rw [he];exact V.zero_mem),dw⟩
      · have ne:i≠z := fun eq=>drop.1 (eq ▸ hi)
        rw [Function.update_of_ne ne]
        exact ⟨old_mem (cols i hi).1,(cols i hi).2⟩
    · intro direct i hi
      obtain ⟨before,reg⟩:=Bool.and_eq_true_iff.mp direct
      have reg' : z=a+b := of_decide_eq_true reg
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]
        simpa [w,nextRaw,reg',u] using mu before
      · have ne:i≠z := fun eq=>drop.1 (eq ▸ hi)
        rw [Function.update_of_ne ne]
        exact oldMonic before _ hi
#print axioms listed_simple
#print axioms representation
end
end MF25.ChapterSix.PhysicalWord
