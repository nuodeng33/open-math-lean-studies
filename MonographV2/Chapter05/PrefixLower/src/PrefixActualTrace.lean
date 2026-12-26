import PrefixActualLedger
open MultiplicationBudget
open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section
variable {F K:Type} [Field F] [Field K] [CharZero K] [Algebra F K]
inductive ActualTrace (F:Type) [Field F] [Algebra F K] (h:ℕ) : ℕ→Space K→Finset ℕ→ℕ→Finset K→Prop where
  | start : ActualTrace F h 0 (inputs K) {0,1} 0 ∅
  | step {n e z:ℕ} {V:Space K} {D:Finset ℕ} {s t:Finset K} {f g:K[X]}
      (old:ActualTrace F h n V D e s) (hf:Clean V f) (hg:Clean V g)
      (ok:Choice D f.natDegree g.natDegree z) (cap:RepeatBound D f.natDegree g.natDegree z)
      (gap:SquareGap D f.natDegree z)
      (rec:PrefixRecorded F h (adjoin V (f*g)) (insert z D) (n+1) (paid h n e+fee D n f.natDegree g.natDegree z) t)
      (readlow:∀ p:K[X],p∈adjoin V (f*g)→p∉V→z≤p.natDegree)
      (low:∀ A,A<z→LowSame A V (adjoin V (f*g))) :
      ActualTrace F h (n+1) (adjoin V (f*g)) (insert z D) (paid h n e+fee D n f.natDegree g.natDegree z) t
variable {h n e b:ℕ} {V:Space K} {D:Finset ℕ} {s:Finset K}
 theorem ActualTrace.record (tr:ActualTrace F h n V D e s) : PrefixRecorded F h V D n e s := by
  cases tr with
  | start=>exact PrefixRecorded.start
  | step old hf hg ok cap gap rec readlow low=>exact rec
 theorem PrefixHistory.trace (H:PrefixHistory F h b n V) : ∃ D e s,ActualTrace F h n V D e s := by
  induction H with
  | start=>exact ⟨_,_,_,.start⟩
  | @step n V f g old hf hg bound fresh cut ih=>
    obtain ⟨D,e,s,tr⟩:=ih
    suffices next : ∀ a b:K[X],a∈V→b∈V→b.natDegree≤a.natDegree→a*b∉V→∃ D' e' s',ActualTrace F h (n+1) (adjoin V (a*b)) D' e' s' by
      rcases le_total g.natDegree f.natDegree with le|le
      · exact next f g hf hg le fresh
      rw [mul_comm] at fresh ⊢
      exact next g f hg hf le fresh
    intro a b ha hb' ord fr
    obtain ⟨F₁,G₁,hF,hG,eF,eG,hout,adj⟩:=normalize_pair (unit_mem old.history) ha hb' fr
    obtain ⟨z,t,rec,ok,cap,gap,rd,low⟩:=tr.record.next old.history hF hG (by omega) hout cut
    rw [adj]
    exact ⟨_,_,_,.step tr hF hG ok cap gap rec rd low⟩
omit [CharZero K] in
theorem history_raise_cap {b B:ℕ} (H:History b n V) (le:b≤B) : History B n V := by
  induction H with
  | start=>exact .start
  | step old left right bound fresh ih=>exact .step ih left right (bound.trans le) fresh
 theorem ActualTrace.history (tr:ActualTrace F h n V D e s) : ∃ b:ℕ,History b n V := by
  induction tr with
  | start=>exact ⟨0,.start⟩
  | @step n e z V D s t f g old hf hg ok cap gap rec rd low ih=>
    obtain ⟨b,H⟩:=ih
    have fresh:f*g∉V:=by
      intro hmem
      have he:adjoin V (f*g)=V:=le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr hmem)) le_sup_left
      have hp:=rec.piv
      rw [he] at hp
      obtain ⟨q,hq,hn,hd⟩:=(hp z).mp (Finset.mem_insert_self _ _)
      exact ok.fresh (hd ▸ old.record.piv.mem hq hn)
    exact ⟨max b (f*g).natDegree,.step (history_raise_cap H (le_max_left ..)) hf.mem hg.mem (le_max_right ..) fresh⟩
variable {r:ℕ}
 theorem unused_penultimate [Algebra ℚ F] [IsScalarTower ℚ F K] {W:Space K} {D0:Finset ℕ} {e0 z:ℕ} {s0:Finset K} {f g p:K[X]}
    (old:ActualTrace F h n W D0 e0 s0) (low:∀ A,A<z→LowSame A W V)
    (hf:f∈V) (hg:g∈V) (hp:p∈adjoin V (f*g)) (hd:p.natDegree=r)
    (hz:r<z) (hs:f.natDegree+g.natDegree<z) (big:(n+1)^2+1<r)
    (hi:AlgebraicIndependent F (fun i:Fin (r+1)=>p.coeff i.val)) : False := by
  let A:=max r (f.natDegree+g.natDegree)
  have hA:A<z:=max_lt hz hs
  have hl:=low A hA
  have hF:f∈W:=hl _ (by dsimp [A];omega) hf
  have hG:g∈W:=hl _ (by dsimp [A];omega) hg
  obtain ⟨v,hv,c,he⟩:=split_mem hp
  have hve:v=p-c • (f*g):=by rw [he];abel
  have hvd:v.natDegree≤A:=by
    rw [hve]
    exact (natDegree_sub_le ..).trans (max_le (hd.trans_le (le_max_left ..)) ((natDegree_smul_le ..).trans (natDegree_mul_le.trans (le_max_right ..))))
  have hvW:v∈W:=hl _ hvd hv
  have hP:p∈adjoin W (f*g):=by rw [he];exact (adjoin W (f*g)).add_mem (old_mem hvW) ((adjoin W (f*g)).smul_mem _ (new_mem _ _))
  have hiQ:AlgebraicIndependent ℚ (fun i:Fin (r+1)=>p.coeff i.val):=AlgebraicIndependent.restrictScalars (algebraMap ℚ F).injective hi
  obtain ⟨b,H⟩:=old.history
  by_cases fresh:f*g∈W
  · rw [show adjoin W (f*g)=W from le_antisymm (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr fresh)) le_sup_left] at hP
    have hh:=(history_budget H).upper hP hiQ
    have hpow := Nat.pow_le_pow_left (Nat.le_succ n) 2
    exact big.not_ge (hh.trans (Nat.add_le_add_right hpow 1))
  have H':History (max b (f*g).natDegree) (n+1) (adjoin W (f*g)):=.step (history_raise_cap H (le_max_left ..)) hF hG (le_max_right ..) fresh
  have hh:=(history_budget H').upper hP hiQ
  omega
 def LowParallel (V:Space K) (p:K[X]) (j A:ℕ) : Prop :=
  ∃ v∈V,∃ a b:Fin j→K[X],(∀ i,a i∈V ∧ (a i).natDegree≤A) ∧
    (∀ i,b i∈V ∧ (b i).natDegree≤A) ∧ p=v+∑ i,a i*b i
omit [CharZero K] in
theorem LowParallel.repr {p:K[X]} {j A:ℕ} (H:LowParallel V p j A) :
    ∃ v∈V,∃ a b:Fin j→K[X],(∀ i,a i∈V) ∧ (∀ i,b i∈V) ∧ p=v+∑ i,a i*b i := by
  obtain ⟨v,hv,a,b,ha,hb,he⟩:=H
  exact ⟨v,hv,a,b,fun i=>(ha i).1,fun i=>(hb i).1,he⟩
omit [CharZero K] in
theorem init_parallel {f g p:K[X]} (hf:f∈V) (hg:g∈V) (hgord:g.natDegree≤f.natDegree)
    (hp:p∈adjoin V (f*g)) : LowParallel V p 1 f.natDegree := by
  obtain ⟨v,hv,c,rfl⟩:=split_mem hp
  refine ⟨v,hv,fun _=>c • f,fun _=>g,fun _=>⟨V.smul_mem _ hf,natDegree_smul_le ..⟩,fun _=>⟨hg,hgord⟩,?_⟩
  rw [Fin.sum_univ_one];simp only [smul_eq_C_mul,mul_assoc]
omit [CharZero K] in
theorem peel_parallel {W:Space K} {p f g:K[X]} {j A z:ℕ} (old:LowParallel (adjoin W (f*g)) p j A)
    (hf:f∈W) (hg:g∈W) (hgord:g.natDegree≤f.natDegree)
    (low:∀ B,B<z→LowSame B W (adjoin W (f*g))) (hA:max A f.natDegree<z) :
    LowParallel W p (j+1) (max A f.natDegree) := by
  obtain ⟨v,hv,a,b,ha,hb,he⟩:=old
  obtain ⟨w,hw,c,hvEq⟩:=split_mem hv
  let B:=max A f.natDegree
  have hl:=low B hA
  have ha' (i:Fin j):a i∈W ∧ (a i).natDegree≤B:=⟨hl _ ((ha i).2.trans (le_max_left ..)) (ha i).1,(ha i).2.trans (le_max_left ..)⟩
  have hb' (i:Fin j):b i∈W ∧ (b i).natDegree≤B:=⟨hl _ ((hb i).2.trans (le_max_left ..)) (hb i).1,(hb i).2.trans (le_max_left ..)⟩
  refine ⟨w,hw,Fin.cons (c • f) a,Fin.cons g b,?_,?_,?_⟩
  · intro i;refine Fin.cases ?_ (fun k=>ha' k) i
    exact ⟨W.smul_mem _ hf,(natDegree_smul_le ..).trans (le_max_right ..)⟩
  · intro i;refine Fin.cases ?_ (fun k=>hb' k) i
    exact ⟨hg,hgord.trans (le_max_right ..)⟩
  · rw [he,hvEq,Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_zero,Fin.cons_succ,smul_eq_C_mul]
    ring
end
end MF25.PrefixFreedom
