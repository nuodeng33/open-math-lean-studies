import PrefixCutSpace
import PrefixFiniteDP
import PrefixPaymentNew
import PrefixAlgebraicRank
import PrefixReverseLow
import PrefixSquareGap
open MultiplicationBudget
open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section
open scoped Classical
variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
variable {h n e b r : ℕ} {V : Space K} {D : Finset ℕ} {s : Finset K} {p f g : K[X]}
 theorem CutTrack.card (tr : CutTrack h D n e) : D.card=n+2 := by
  induction tr with
  | start => decide
  | step old ok cap ih => rw [Finset.card_insert_of_notMem ok.fresh,ih]
 theorem CutTrack.fixed (tr : CutTrack h D n e) : (0:ℕ)∈D ∧ (1:ℕ)∈D := by
  induction tr with
  | start => decide
  | step old ok cap ih => exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_of_mem ih.2⟩
 structure PrefixRecorded (F : Type) [Field F] [Algebra F K] (h:ℕ) (V:Space K) (D:Finset ℕ) (n e:ℕ) (s:Finset K) : Prop where
  track : CutTrack h D n e
  piv : Pivots V D
  field : Defined (generated s) V
  cost : ∃ q:ℕ, trRank (F:=F) s≤(q:ℕ∞) ∧ q+e+n≤n^2
 theorem paid_defined (rec:PrefixRecorded F h V D n e s) (hc:n=4→CutSmall F h V) :
     ∃ t:Finset K, ∃ q:ℕ, Defined (generated t) V ∧ trRank (F:=F) t≤(q:ℕ∞) ∧ q+paid h n e+n≤n^2 := by
  obtain ⟨q,hq,hle⟩:=rec.cost
  by_cases hn:n=4
  · by_cases he:12-h≤e
    · exact ⟨s,q,rec.field,hq,by simpa [paid,hn,max_eq_left he] using hle⟩
    · obtain ⟨t,ht,hr⟩:=hc hn
      refine ⟨t,h,ht,hr,?_⟩
      rw [paid,ite_eq_left hn,max_eq_right (by omega),hn]
      norm_num
      omega
  · exact ⟨s,q,rec.field,hq,by simpa [paid,hn] using hle⟩
 theorem PrefixRecorded.next (rec:PrefixRecorded F h V D n e s) (hist:History b n V)
    (hf:Clean V f) (hg:Clean V g) (ord:g.natDegree≤f.natDegree)
    (out:f*g∉V) (hc:n=4→CutSmall F h V) :
    ∃ z t, PrefixRecorded F h (adjoin V (f*g)) (insert z D) (n+1)
      (paid h n e+fee D n f.natDegree g.natDegree z) t ∧
      Choice D f.natDegree g.natDegree z ∧ RepeatBound D f.natDegree g.natDegree z ∧
      SquareGap D f.natDegree z ∧
      (∀ p:K[X],p∈adjoin V (f*g)→p∉V→z≤p.natDegree) ∧
      (∀ A, A<z→LowSame A V (adjoin V (f*g))) := by
  obtain ⟨t,q,dt,hq,hcost⟩:=paid_defined rec hc
  obtain ⟨v,u,hv,hz,le,mon,eu,ez,rows,adj,pnext⟩:=monic_remainder rec.piv out rec.track.fixed.1
  have ok:=Choice.of_pair hf hg rec.piv ord hv hz le
  have cap:=repeat_bound hist rec.piv hf hg out hv hz
  obtain ⟨w,paidw,dw⟩:=pay_fee_new hf hg rec.piv hv dt rec.track.card rec.track.fixed.1 rfl mon eu ez rows adj
  have hr:=trRank_add_new (F:=F) hq (show w.card≤w.card from le_rfl)
  refine ⟨_,t∪w,⟨rec.track.step ok cap,pnext,dw,⟨q+w.card,hr,?_⟩⟩,ok,cap,square_gap hist rec.piv hf hg hv rfl ok,?_,?_⟩
  · nlinarith only [hcost,paidw]
  · intro p hp hout
    rw [adj] at hp
    rw [←ez]
    exact new_pivot_le rec.piv (by rwa [ez]) hp hout
  · intro A hA
    rw [adj]
    exact low_adjoin rec.piv mon.ne_zero (by rwa [ez]) (by rwa [ez])
 theorem PrefixRecorded.start : PrefixRecorded (K:=K) F h (inputs K) {0,1} 0 0 ∅ := by
  refine ⟨.start,pivot_inputs K,inputs_defined _,⟨0,?_,by simp⟩⟩
  simp [trRank]
 def hasPrefixRecord (F : Type) [Field F] [Algebra F K] (h:ℕ) (V:Space K) (n:ℕ) : Prop :=
  ∃ D e s,PrefixRecorded F h V D n e s
 theorem prefix_extend (rec:hasPrefixRecord F h V n) (hist:History b n V)
    (hf:f∈V) (hg:g∈V) (ord:g.natDegree≤f.natDegree) (out:f*g∉V)
    (hc:n=4→CutSmall F h V) : hasPrefixRecord F h (adjoin V (f*g)) (n+1) := by
  obtain ⟨D,e,s,H⟩:=rec
  obtain ⟨F₁,G₁,hF,hG,eF,eG,hout,adj⟩:=normalize_pair (unit_mem hist) hf hg out
  obtain ⟨z,t,H',_,_,_,_,_⟩:=H.next hist hF hG (by omega) hout hc
  rw [adj]
  exact ⟨_,_,_,H'⟩
 theorem prefix_readout_low [Algebra ℚ F] [IsScalarTower ℚ F K] (hdef:Defined (generated s) V) (piv:Pivots V D)
    (hp:p∈V) (hd:p.natDegree=r)
    (hi:AlgebraicIndependent F (fun j:Fin (r+1)=>p.coeff j.val))
    {q:ℕ} (hq:trRank (F:=F) s≤(q:ℕ∞)) : r+1+rank D r≤q+D.card := by
  classical
  let t := (firstRows D r).image p.coeff
  have ht:=hdef.mono (generated_mono (show s⊆s∪t from Finset.subset_union_left))
  have hx:Over (generated (s∪t)) p:=ht.known piv hp fun j hj le=>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff
      (Finset.mem_filter.mpr ⟨hj,le.trans_eq hd⟩)))
  have hb:=trRank_readout (F:=F) hi (fun i=>hx i.val)
  have htRank:=trRank_add_new (F:=F) hq (show t.card≤(firstRows D r).card from Finset.card_image_le)
  have hbound:(r+1:ℕ)≤q+(firstRows D r).card := by exact_mod_cast hb.trans htRank
  have hsplit:=rank_split D r
  omega
inductive PrefixHistory (F:Type) [Field F] [Algebra F K] (h b:ℕ) : ℕ→Space K→Prop where
  | start : PrefixHistory F h b 0 (inputs K)
  | step {n:ℕ} {V:Space K} {f g:K[X]} (old:PrefixHistory F h b n V)
      (left:f∈V) (right:g∈V) (bound:(f*g).natDegree≤b) (fresh:f*g∉V)
      (cut:n=4→CutSmall F h V) : PrefixHistory F h b (n+1) (adjoin V (f*g))
 theorem PrefixHistory.history (H:PrefixHistory F h b n V) : History b n V := by
  induction H with
  | start => exact .start
  | step old left right bound fresh cut ih => exact .step ih left right bound fresh
 theorem PrefixHistory.record (H:PrefixHistory F h b n V) : hasPrefixRecord F h V n := by
  induction H with
  | start => exact ⟨_,_,_,PrefixRecorded.start⟩
  | @step n V f g old left right bound fresh cut ih =>
    rcases le_total g.natDegree f.natDegree with le|le
    · exact prefix_extend ih old.history left right le fresh cut
    rw [mul_comm] at fresh ⊢
    exact prefix_extend ih old.history right left le fresh cut
 theorem prefix_terminal [Algebra ℚ F] [IsScalarTower ℚ F K] (rec:PrefixRecorded F h V D n e s) (hist:History b n V)
    (hf:Clean V f) (hg:Clean V g) (ord:g.natDegree≤f.natDegree) (fresh:f*g∉V)
    (hc:n=4→CutSmall F h V) (hp:p∈adjoin V (f*g)) (out:p∉V) (hd:p.natDegree=r)
    (hi:AlgebraicIndependent F (fun j:Fin (r+1)=>p.coeff j.val)) :
    ∃ z, Choice D f.natDegree g.natDegree z ∧ RepeatBound D f.natDegree g.natDegree z ∧
      r∈insert z D ∧ z≤r ∧ r+paid h n e+fee D n f.natDegree g.natDegree z+
        rank (insert z D) r≤(n+1)*(n+1)+1 := by
  obtain ⟨z,t,H,ok,cap,_,low,_⟩:=rec.next hist hf hg ord fresh hc
  obtain ⟨q,hq,hcost⟩:=H.cost
  have cnt:=prefix_readout_low H.field H.piv hp hd hi hq
  have hn:p≠0:=fun he=>out (he ▸ V.zero_mem)
  have hr:=H.piv.mem hp hn
  rw [hd] at hr
  have hz:=low p hp out
  rw [hd] at hz
  have hcard:=H.track.card
  rw [hcard] at cnt
  exact ⟨z,ok,cap,hr,hz,by nlinarith only [cnt,hcost]⟩
#print axioms prefix_terminal
end
end MF25.PrefixFreedom
