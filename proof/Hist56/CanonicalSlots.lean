module
public import Hist56.BasisData

@[expose] public section

-- CanonicalZeroRows.lean
section

/-! Remove the two constant coordinates at every gate.
    The readout still has an arbitrary constant. -/
namespace MF25.ChapterSix.PhysicalWord
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
open MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section

inductive AssignedClean : GateWord → RealRows → Prop
  | start : AssignedClean [] firstRows
  | step {l r} (hist : AssignedClean l r) (a b z : ℕ) (A B : ℕ → ℝ)
      (ha : A 0 = 0) (hb : B 0 = 0) :
    AssignedClean ((a,b,z)::l) (Function.update r z (nextRaw (gatePivots l) r a b z A B))

private def trimConstant (A : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else A i

private theorem split_head {l : GateWord} {r : RealRows} (h : r 0 = 1)
    {a : ℕ} (ha : 0 < a) (A : ℕ → ℝ) :
    head (gatePivots l) r a A =
      head (gatePivots l) r a (trimConstant A) + C (A 0) := by
  let I := (gatePivots l).filter (· < a)
  have hi : 0 ∈ I := Finset.mem_filter.mpr ⟨gate_zero l, ha⟩
  have eq : combination (gatePivots l) r a A =
      combination (gatePivots l) r a (trimConstant A) + C (A 0) := by
    have replace : (∑ i ∈ I, C (A i) * r i) =
        ∑ i ∈ I, (C (trimConstant A i) * r i + if i = 0 then C (A 0) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi0 : i = 0
      · subst i
        simp [h,trimConstant]
      · simp [hi0,trimConstant]
    rw [Finset.sum_add_distrib] at replace
    have one : (∑ i ∈ I, if i = 0 then C (A 0) else 0) = C (A 0) := by simp [hi]
    rw [one] at replace
    exact replace
  rw [head,head,eq,add_assoc]

private theorem head_mem {r : RealRows} {D V} (cols : represents V D r)
    {a} (ha : a ∈ D) (A : ℕ → ℝ) : head D r a A ∈ V := by
  refine V.add_mem (cols a ha).1 ?_
  apply Submodule.sum_mem
  intro i hi
  rw [← Polynomial.smul_eq_C_mul]
  exact V.smul_mem _ (cols i (Finset.mem_filter.mp hi).1).1

private theorem no_constant_product {l : GateWord} {V : Reg} {r : RealRows}
    (s : represents V (gatePivots l) r) (h0 : r 0 = 1)
    {a b} (ia : a ∈ gatePivots l) (ib : b ∈ gatePivots l) (pa : 0 < a) (pb : 0 < b)
    (A B : ℕ → ℝ) :
    augment V (head (gatePivots l) r a A * head (gatePivots l) r b B) =
    augment V (head (gatePivots l) r a (trimConstant A) * head (gatePivots l) r b (trimConstant B)) := by
  apply augment_eq
  rw [split_head h0 pa A,split_head h0 pb B]
  let F := head (gatePivots l) r a (trimConstant A)
  let G := head (gatePivots l) r b (trimConstant B)
  have one : (1 : ℝ[X]) ∈ V := h0 ▸ (s 0 (gate_zero l)).1
  have mul {u : ℝ[X]} (w : ℝ) (hu : u ∈ V) : C w * u ∈ V := by
    rw [← Polynomial.smul_eq_C_mul]
    exact V.smul_mem _ hu
  have eq : (F + C (A 0)) * (G + C (B 0)) - F * G =
      C (B 0) * F + C (A 0) * G + C (A 0 * B 0) * 1 := by rw [map_mul]; ring
  have left : F ∈ V := head_mem s ia _
  have right : G ∈ V := head_mem s ib _
  change (F + C (A 0)) * (G + C (B 0)) - F * G ∈ V
  rw [eq]
  exact V.add_mem (V.add_mem (mul _ left) (mul _ right)) (mul _ one)

theorem representation_clean {l V} (hh:GateHistory l V) (ok:simpleRows l=true) :
    ∃ r, AssignedClean l r ∧ r 0 = 1 ∧ represents V (gatePivots l) r ∧
      (ordinary l=true → ∀i∈gatePivots l,(r i).Monic) := by
  induction hh with
  | start =>
    refine ⟨firstRows,.start,rfl,?_,?_⟩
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
    obtain ⟨r,assigned,h0,cols,oldMonic⟩:=ih prior
    let D:=gatePivots l
    obtain ⟨e,_,ge,_⟩:=prev.funded
    obtain ⟨f,_,gf,_⟩:=pay
    obtain ⟨ia,ib,pb,ba,drop⟩:=rule
    obtain ⟨A₀,B₀,raw⟩:=raw_product_lift ge cols hp.mem hq.mem hp.monic.ne_zero hq.monic.ne_zero
    rw [ha,hb] at raw
    let A := trimConstant A₀
    let B := trimConstant B₀
    have eq := raw.trans (no_constant_product cols h0 ia ib (pb.trans_le ba) pb A₀ B₀)
    let W:=augment V (p*q)
    let u:=head D r a A*head D r b B
    let w:=nextRaw D r a b z A B
    change W=augment V u at eq
    have hu:u∈W := eq ▸ new_mem _ _
    have nu:u∉V := by
      intro inV
      have le:W≤V := eq ▸ augment_le le_rfl inV
      exact illegal (le (new_mem _ _))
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
    have zero_ne : 0 ≠ z := fun he => drop.1 (he ▸ gate_zero l)
    refine ⟨Function.update r z w,assigned.step a b z A B (by rfl) (by rfl),?_,?_,?_⟩
    · rw [Function.update_of_ne zero_ne,h0]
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
#print axioms representation_clean
end
end MF25.ChapterSix.PhysicalWord
end

-- CanonicalFreeCoordinates.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
noncomputable section
/-- Both gate operands omit the constant column. The final readout has its own free constant. -/
def ZeroSlots (n : ℕ) (v : Params) : Prop := ∀ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n) (side : ℕ), v i side 0 = 0
theorem canonical_coordinates {l r} (h:AssignedClean l r) :
    ∃v:Params, freeRows l v=r ∧ ZeroSlots l.length v := by
  induction h with
  | start => exact ⟨fun _ _ _=>0,rfl,fun _ _ _ _=>rfl⟩
  | @step l r _ a b z A B az bz ih =>
    obtain ⟨v,eq,sz⟩:=ih
    let w : Params := Function.update v (l.length+1) (fun s=>if s=0 then A else B)
    have prev : freeRows l w=r := (free_congr l (w:=v) (by
      intro i hi
      exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
    refine ⟨w,?_,?_⟩
    · rw [freeRows,prev]
      simp [w]
    · intro i lo hi side
      by_cases h:i=l.length+1
      · subst i
        change ((Function.update v (l.length+1) (fun s=>if s=0 then A else B)) (l.length+1) side) 0=0
        rw [Function.update_self]
        split <;> assumption
      · have old : w i=v i := Function.update_of_ne h ..
        change w i side 0=0
        rw [old]
        exact sz i lo (by simp only [List.length_cons] at hi;omega) side
theorem word_lifts_canonical {l V} (g:GateHistory l V) (hl:l∈listed32) {p:Pol} (hp:p∈V) :
    ∃v:Params, ZeroSlots l.length v ∧ represents V (gatePivots l) (freeRows l v) ∧ freeOutput l v=p := by
  obtain ⟨r,ha,_,hr,_⟩:=representation_clean g (listed_simple l hl)
  obtain ⟨v,eq,sz⟩:=canonical_coordinates ha
  obtain ⟨e,_,hg,_⟩:=g.funded
  obtain ⟨c,hc⟩:=readout hg hr hp
  let w : Params:=Function.update v (l.length+1) (fun _=>c)
  have prev : freeRows l w=r := (free_congr l (w:=v) (by
    intro i hi;exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
  refine ⟨w,?_,prev ▸ hr,?_⟩
  · intro i lo hi side
    have old : w i=v i := Function.update_of_ne (by omega : i≠l.length+1) ..
    change w i side 0=0
    rw [old]
    exact sz i lo hi side
  · simpa only [freeOutput,prev,w,Function.update_self] using hc
#print axioms word_lifts_canonical
end
end MF25.ChapterSix.PhysicalWord
end
