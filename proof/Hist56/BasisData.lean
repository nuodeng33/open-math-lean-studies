module
public import Hist56.RegisterPrefix
public import Hist56.Pricing
public import Hist56.Restored

@[expose] public section

-- ReversePhysicalBasis.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
/-- Input coordinates before the degree-a head, in the actual (possibly not monic)
registers retained by the chart, rather than a separately chosen reduced basis. -/
def under (D:Finset ℕ) (r:ℕ→ℝ[X]) (a:ℕ) : Reg :=
    Submodule.span ℝ {q | ∃ i∈D, i<a ∧ r i=q}
theorem under_mono {D r} {a b:ℕ} (h:a≤b) : under D r a ≤ under D r b := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,lt,rfl⟩;exact ⟨i,hi,lt.trans_le h,rfl⟩
private theorem top_drop {p r:ℝ[X]} (nr:r≠0) (h:p.natDegree=r.natDegree) :
    p-C (p.leadingCoeff/r.leadingCoeff)*r=0 ∨
    (p-C (p.leadingCoeff/r.leadingCoeff)*r).natDegree < p.natDegree := by
  let t:=p-C (p.leadingCoeff/r.leadingCoeff)*r
  by_cases ht:t=0
  · exact Or.inl ht
  have le : t.natDegree≤p.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans h.ge))
  have hc : t.coeff p.natDegree=0 := by
    rw [show t=p-C _*r from rfl,coeff_sub,coeff_natDegree,coeff_C_mul,h,coeff_natDegree,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr nr),sub_self]
  exact Or.inr (lt_of_le_of_ne le fun eq=>leadingCoeff_ne_zero.mpr ht
    (by rwa [←eq,coeff_natDegree] at hc))
theorem raw_lower_span {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p} (hp:p∈V) :
    p∈under D r (p.natDegree+1) := by
  have aux (n:ℕ) : ∀ q∈V, q.natDegree=n → q∈under D r (n+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq dq
      by_cases z:q=0
      · exact by rw [z]; exact (under D r (n+1)).zero_mem
      have hn : n∈D := dq ▸ h.shape q hq z
      obtain ⟨hr,nr,dr⟩:=cols n hn
      let c:=q.leadingCoeff/(r n).leadingCoeff
      let t:=q-C c*r n
      have mt : t∈V := V.sub_mem hq (mul_C_mem c hr)
      have low : t∈under D r (n+1) := by
        rcases top_drop nr (dq.trans dr.symm) with eq|lt
        · exact by rw [show t=0 from eq];exact (under D r (n+1)).zero_mem
        · exact under_mono (Nat.succ_le_succ (lt.trans_eq dq).le)
            (ih t.natDegree (lt.trans_eq dq) t mt rfl)
      have rlow : r n∈under D r (n+1) := Submodule.subset_span ⟨n,hn,Nat.lt_succ_self _,rfl⟩
      simpa only [t,sub_add_cancel] using (under D r (n+1)).add_mem low (mul_C_mem c rlow)
  exact aux _ p hp rfl
theorem actual_factor {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p} (hp:p∈V) (np:p≠0) :
    ∃ c:ℝ, c≠0 ∧ ∃ L∈under D r p.natDegree, p=C c*(r p.natDegree+L) := by
  let a:=p.natDegree
  obtain ⟨hr,nr,dr⟩:=cols a (h.shape p hp np)
  let c:=p.leadingCoeff/(r a).leadingCoeff
  have nc:c≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr np) (leadingCoeff_ne_zero.mpr nr)
  let t:=p-C c*r a
  have mt : t∈V := V.sub_mem hp (mul_C_mem c hr)
  have low : t∈under D r a := by
    rcases top_drop nr dr.symm with eq|lt
    · exact by rw [show t=0 from eq];exact (under D r a).zero_mem
    · exact under_mono (Nat.succ_le_of_lt lt) (raw_lower_span h cols mt)
  refine ⟨c,nc,C c⁻¹*t,mul_C_mem _ low,?_⟩
  rw [mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ nc,map_one,one_mul]
  dsimp only [t]
  abel
/-- At the unique repeated head, if no old pivot lies strictly between the
intended new pivot and the cancelled top then the unreduced product difference
already has the exact new degree (it is not merely bounded above). -/
theorem cancellation_exact {D : Finset ℕ} {V W : Reg} {e f : ℕ→ℝ[X]} {u:ℝ[X]} {z t:ℕ}
    (old:GateRows V D e) (new:GateRows W (insert z D) f) (inc:V≤W) (hu:u∈W) (out:u∉V)
    (lt:u.natDegree<t) (gap:∀ i ∈ D, z < i → t ≤ i) : u.natDegree=z := by
  have nz : u≠0 := fun eq=>out (by rw [eq];exact V.zero_mem)
  rcases Finset.mem_insert.mp (new.shape u hu nz) with hx|hx
  · exact hx
  rcases lt_trichotomy u.natDegree z with lo|eq|hi
  · exact False.elim (out ((pivot_slice_stable old new inc lo).mp hu))
  · exact eq
  · exact False.elim (lt.not_ge (gap _ hx hi))
def combination (D:Finset ℕ) (r:ℕ→ℝ[X]) (a:ℕ) (v:ℕ→ℝ) : ℝ[X] :=
  ∑ i∈D.filter (·<a), C (v i)*r i
theorem coordinates {D r a} {q:ℝ[X]} (hq:q∈under D r a) :
    ∃ v:ℕ→ℝ, combination D r a v=q := by
  classical
  have e : {y:ℝ[X]|∃ i∈D,i<a ∧ r i=y} = r '' (↑(D.filter (·<a)): Set ℕ) := by
    ext y;simp [and_assoc]
  rw [under,e] at hq
  obtain ⟨v,hv⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hq
  exact ⟨v,by simpa only [combination,Polynomial.smul_eq_C_mul] using hv⟩
theorem raw_product_lift {V D e} (h:GateRows V D e) {r:ℕ→ℝ[X]}
    (cols:∀ i∈D,r i∈V ∧ r i≠0 ∧ (r i).natDegree=i) {p q:ℝ[X]}
    (hp:p∈V) (hq:q∈V) (np:p≠0) (nq:q≠0) :
    ∃ A B:ℕ→ℝ, augment V (p*q)=augment V
      ((r p.natDegree+combination D r p.natDegree A)*
       (r q.natDegree+combination D r q.natDegree B)) := by
  obtain ⟨c,nc,L,hL,ep⟩:=actual_factor h cols hp np
  obtain ⟨d,nd,M,hM,eq⟩:=actual_factor h cols hq nq
  obtain ⟨A,hA⟩:=coordinates hL
  obtain ⟨B,hB⟩:=coordinates hM
  refine ⟨A,B,?_⟩
  rw [hA,hB]
  have ee : p*q=C (c*d)*((r p.natDegree+L)*(r q.natDegree+M)) := by
    calc p*q = (C c*(r p.natDegree+L))*(C d*(r q.natDegree+M)) := congrArg₂ (·*·) ep eq
         _ = _ := by rw [map_mul];ring
  rw [ee,augment_scale V (mul_ne_zero nc nd)]
#print axioms raw_product_lift

#print axioms actual_factor
#print axioms cancellation_exact
end
end MF25.ChapterSix.PhysicalWord
end

-- ReverseFreeSystem.lean
section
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
end

-- ReverseFreeEval.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section
def freeRows : GateWord → Params → RealRows
  | [], _ => firstRows
  | (a,b,z)::l, v =>
    let old := freeRows l v
    Function.update old z (nextRaw (gatePivots l) old a b z
      (v (l.length+1) 0) (v (l.length+1) 1))
def freeOutput (l : GateWord) (v : Params) : Pol :=
  ∑ i ∈ gatePivots l, C (v (l.length+1) 0 i) * (freeRows l v i)
theorem free_congr (l:GateWord) {v w:Params} (h:∀i, i≤l.length → v i=w i) :
    freeRows l v=freeRows l w := by
  induction l with
  | nil=>rfl
  | cons u l ih =>
    obtain ⟨a,b,z⟩:=u
    have sub:=ih (fun i hi=>h i (by simp only [List.length_cons];omega))
    have top:=h (l.length+1) (by rfl)
    simp only [freeRows,sub,top]
theorem old_row {a b z i} (l:GateWord) (v:Params) (h:i≠z) :
  freeRows ((a,b,z)::l) v i = freeRows l v i := Function.update_of_ne h ..
theorem new_row (a b z) (l:GateWord) (v:Params) :
  freeRows ((a,b,z)::l) v z=nextRaw (gatePivots l) (freeRows l v) a b z
      (v (l.length+1) 0) (v (l.length+1) 1) := Function.update_self ..
theorem assigned_coordinates {l r} (h:Assigned l r) : ∃v:Params,freeRows l v=r := by
  induction h with
  | start=>exact ⟨fun _ _ _=>0,rfl⟩
  | @step l r _ a b z A B ih =>
    obtain ⟨v,eq⟩:=ih
    let w : Params := Function.update v (l.length+1) (fun s=>if s=0 then A else B)
    have prev : freeRows l w=r := (free_congr l (w:=v) (by
      intro i hi
      exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
    refine ⟨w,?_⟩
    rw [freeRows,prev]
    simp [w]
theorem readout {V D e} (g:GateRows V D e) {r:RealRows} (gr:represents V D r) {p:Pol} (hp:p∈V) :
    ∃ A:ℕ→ℝ, ∑ i∈D,C (A i)*r i=p := by
  have sub: under D r (p.natDegree+1) ≤ Submodule.span ℝ (r '' (D:Set ℕ)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,_,rfl⟩;exact ⟨i,hi,rfl⟩
  have hg:=sub (raw_lower_span g gr hp)
  obtain ⟨v,hv⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hg
  exact ⟨v,by simpa only [Polynomial.smul_eq_C_mul] using hv⟩
/-- Converse in one parameter file, with all lower scalar coordinates free.
The nine forced high-row identities, not the gate choices or output reconstruction,
are the remaining distinction from the actual published chart specialization. -/
theorem word_lifts_to_free {l V} (g:GateHistory l V) (hl:l∈listed32) {p:Pol} (hp:p∈V) :
    ∃v:Params, represents V (gatePivots l) (freeRows l v) ∧ freeOutput l v=p := by
  obtain ⟨r,ha,hr,_⟩:=representation g (listed_simple l hl)
  obtain ⟨v,eq⟩:=assigned_coordinates ha
  obtain ⟨e,_,hg,_⟩:=g.funded
  obtain ⟨c,hc⟩:=readout hg hr hp
  let w : Params:=Function.update v (l.length+1) (fun _=>c)
  have prev : freeRows l w=r := (free_congr l (w:=v) (by
    intro i hi;exact Function.update_of_ne (by omega : i≠l.length+1) ..)).trans eq
  refine ⟨w,prev ▸ hr,?_⟩
  simpa only [freeOutput,prev,w,Function.update_self] using hc
#print axioms word_lifts_to_free
end
end MF25.ChapterSix.PhysicalWord
end

-- ReverseSumList.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section
theorem sum_list {D : Finset ℕ} (xs : List ℕ) (eq : xs.toFinset=D) (hn : xs.Nodup)
    (f : ℕ→Pol) : ∑ i ∈ D, f i = (xs.map f).sum := by
  subst D
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩:=List.nodup_cons.mp hn
    simp only [List.toFinset_cons, Finset.sum_insert (by simpa using hx : x∉xs.toFinset),
      ih hs,List.map_cons,List.sum_cons]
end
end MF25.ChapterSix.PhysicalWord
end
