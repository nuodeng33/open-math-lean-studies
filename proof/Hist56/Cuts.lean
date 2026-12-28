module
public import Hist56.Restored
public import Hist56.ThreeSquares

@[expose] public section

-- CutSieve.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
abbrev Step := ℕ×ℕ×ℕ
/-- Kernel checked finite cut: certificates need only list all possible children;
no requirement that the proposed list has no extra children. -/
theorem cut {S:Finset GateWord} {r:ℕ} {l:GateWord} (ks:List Step)
    (all:∀ a∈gatePivots l, ∀ b∈gatePivots l, 0<b → b≤a →
      ∀ z∈stepSet r (gatePivots l) a b, (r=0 → z≤56) →
      DropTest (gatePivots l) a b z → Room56 ((a,b,z)::l) r → (a,b,z)∈ks)
    (child:∀ t∈ks,sieve S r (t::l)=true) : sieve S (r+1) l=true := by
  rw [sieve,decide_eq_true_eq]
  intro a ha b hb hp ho z hz he hd hr
  exact child _ (all _ ha _ hb hp ho _ hz he hd hr)
end MF25.ChapterSix.Table56
end

-- CutState.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
abbrev Suitable (D:Finset ℕ) (k n r a b z:ℕ):Prop :=
    56≤gateHeight (insert z D)*2^r ∧ (n+1)^2≤k+gatePrice D a b z+(n+1)+9
theorem cut_state {S:Finset GateWord} {l:GateWord} {r:ℕ}
    {D:Finset ℕ} {k n:ℕ} (d:gatePivots l=D) (money:gateSpent l=k) (len:l.length=n)
    (kids:List Step) (all:∀ a∈D, ∀ b∈D, 0<b → b≤a → ∀ z∈stepSet r D a b,
      (r=0 → z≤56) → DropTest D a b z → Suitable D k n r a b z → (a,b,z)∈kids)
    (next:∀t∈kids,sieve S r (t::l)=true) : sieve S (r+1) l=true := by
  apply cut kids _ next
  intro a ha b hb h₁ h₂ z hz h₃ h₄ h₅
  unfold Room56 at h₅
  simp only [gatePivots,gateSpent,List.length_cons,d,money,len] at h₅
  rw [d] at ha hb hz h₄
  exact all _ ha _ hb h₁ h₂ _ hz h₃ h₄ h₅
end MF25.ChapterSix.Table56
end

-- QuickCut.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
def zList (r:ℕ) (D:Finset ℕ) (a b:ℕ) : List ℕ :=
  if r=0 ∧ 56∉D then [56] else if a+b∈D then List.range (a+b) else [a+b]
theorem zList_mem {r D a b z} (hz:z∈stepSet r D a b) : z∈zList r D a b := by
  unfold stepSet at hz;unfold zList; split <;> rename_i h
  · simpa [h] using hz
  · split <;> rename_i h' <;> simpa [h,h'] using hz
def cutScan (ds:List ℕ) (D:Finset ℕ) (mx k n r:ℕ) (kids:List Step) : Bool :=
 ds.all fun a=>ds.all fun b=>
 if 0<b ∧ b≤a then (zList r D a b).all fun z=>
  if (a,b,z)∈kids then true else
  if ((r=0 → z≤56) ∧ z≤a+b ∧ (z=a+b ∨ a+b∈D) ∧ z∉D ∧ 56≤max mx z*2^r) then
    if (n+1)^2≤k+(lowInputs D a).card+(lowInputs D b).card+(n+1)+9 then
      if DropTest D a b z then decide (¬Suitable D k n r a b z) else true
    else true
  else true
 else true
theorem quick {S:Finset GateWord} {l:GateWord} {r:ℕ} {D:Finset ℕ} {ds:List ℕ} {mx k n:ℕ}
    (d:gatePivots l=D) (money:gateSpent l=k) (len:l.length=n)
    (enum:∀a∈D,a∈ds) (height:gateHeight D=mx) (kids:List Step)
    (good:cutScan ds D mx k n r kids=true)
    (next:∀t∈kids,sieve S r (t::l)=true) : sieve S (r+1) l=true := by
  apply cut_state d money len kids _ next
  intro a ha b hb pos order z step last dr suitable
  have gr:=dr
  obtain ⟨fresh,deg,lead,_⟩:=gr
  have m : gateHeight (insert z D)=max mx z := by
    simp only [gateHeight,Finset.sup_insert,id_eq] at height ⊢; rw [height,max_comm]
  have hh:=suitable.1;rw [m] at hh
  have cost:=suitable.2
  have cheap : (n+1)^2≤k+(lowInputs D a).card+(lowInputs D b).card+(n+1)+9 := by
    have up : gatePrice D a b z≤(lowInputs D a).card+(lowInputs D b).card:=min_le_left ..;omega
  have H:=List.all_eq_true.mp (List.all_eq_true.mp good a (enum _ ha)) b (enum _ hb)
  simp only [ite_eq_left (And.intro pos order)] at H
  have u:=List.all_eq_true.mp H z (zList_mem step)
  by_contra bad
  simp only [ite_eq_right bad,ite_eq_left (show (r=0 → z≤56) ∧ z≤a+b ∧ (z=a+b ∨ a+b∈D) ∧ z∉D ∧ 56≤max mx z*2^r from
    ⟨last,deg,lead,fresh,hh⟩),ite_eq_left cheap,ite_eq_left dr,decide_eq_true_eq] at u
  exact u suitable
end MF25.ChapterSix.Table56
end

-- LeafTools.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns MF25.ChapterSix.RealHistory
private def stepFee (R S:List ℕ) (h u k:ℕ) := min (fee R h u) (min (fee S h u) k)
private theorem fold_start (R S T:List ℕ) (h k:ℕ) : T.foldr (stepFee R S h) k ≤ k := by
  induction T with
  | nil => exact le_rfl
  | cons u t ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
private theorem fold_top (R S T:List ℕ) (h k u:ℕ) (mem:u∈T) :
    T.foldr (stepFee R S h) k ≤ min (fee R h u) (fee S h u) := by
  induction T with
  | nil => simp at mem
  | cons v t ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_min (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    · exact (min_le_right ..).trans ((min_le_right ..).trans (ih hm))
theorem cost_best (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ best D a b z z :=
  fold_start _ _ _ _ _
private theorem early (D:Finset ℕ) (a b z k:ℕ) : best D a b z k ≤ ForcedHigh.price D a b z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (min_le_right ..).trans ih
theorem cost_forced (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ ForcedHigh.price D a b z :=
  (cost_best ..).trans (early ..)
theorem cost_basic (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ gatePrice D a b z := by
  apply (cost_forced ..).trans
  have eq := ForcedHigh.distinct_row_price D a b z
  unfold ForcedHigh.price gatePrice
  apply min_le_min_right; omega
theorem cost_cut (D:Finset ℕ) (a b z u:ℕ) (hu:u<z) : fee56 D a b z ≤ cutFee D a b z u := by
  apply (cost_best ..).trans
  suffices hh: ∀ k, u<k → best D a b z k ≤ cutFee D a b z u from hh z hu
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases e:u=n
    · subst u;exact min_le_left ..
    · exact (min_le_right ..).trans (ih (by omega))
theorem cost_packed (D:Finset ℕ) (a b z u:ℕ) (hu:u∈firstK D a b ++ secondK D a b) :
    fee56 D a b z ≤ min (fee (firstK D a b) (D.card+1+(PackedBudget.highRows D a b z).card) u)
                       (fee (secondK D a b) (D.card+1+(PackedBudget.highRows D a b z).card) u) := by
  rw [fK,sK] at hu ⊢
  exact fold_top _ _ _ _ _ _ hu
theorem tab_basic (l:GateWord) : cash l ≤ gateSpent l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih => obtain ⟨a,b,z⟩:=t;exact Nat.add_le_add ih (cost_basic ..)
theorem tab_cons {l:GateWord} {D:Finset ℕ} {m n a b z:ℕ} (pd:gatePivots l=D) (prior:cash l≤m)
    (fee:fee56 D a b z≤n) : cash ((a,b,z)::l) ≤ m+n := by
  rw [cash,pd];exact Nat.add_le_add prior fee
theorem leaf_mem {S : Finset GateWord} {l:GateWord} (hm:l∈S) : sieve S 0 l=true :=
  decide_eq_true (show endOK S l from Or.inl hm)
theorem leaf_budget {S:Finset GateWord} {l:GateWord} {n:ℕ} (hh:cash l≤n)
    (hb:n+((gatePivots l).filter fun i=>i≤56).card<57) : sieve S 0 l=true := by
  apply decide_eq_true; apply Or.inr;intro h
  have ha:=h.2.2.2.2;omega
theorem leaf_gram {S:Finset GateWord} {l:GateWord} {A B C a b z n:ℕ}
    (hh:cash l≤n) (ha:A<z) (hb:B<z)
    (hc:n+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)<57) :
    sieve S 0 ((A,B,C)::(a,b,z)::l)=true := by
  apply decide_eq_true;apply Or.inr;intro h
  have he:=h.2.2.2.1 ha hb
  omega
theorem candidate_bad (a b z:ℕ) (l:GateWord)
    (hc:¬ candidate (secondK (gatePivots l) a b) z) : gpK ((a,b,z)::l)=false := by simp [gpK,hc]
theorem bad_more {l:GateWord} (t:Step) (hh:gpK l=false) : gpK (t::l)=false := by
  obtain ⟨a,b,z⟩:=t;simp [gpK,hh]
theorem leaf_bad {S:Finset GateWord} {l:GateWord} (hh:gpK l=false) : sieve S 0 l=true := by
  apply decide_eq_true;apply Or.inr;intro h
  rw [gpK_eq] at hh
  exact Bool.noConfusion (hh.symm.trans h.2.2.1)
#print axioms cost_packed
#print axioms leaf_gram
end MF25.ChapterSix.Table56
end

-- Stage53.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
theorem Stage53 {S:Finset GateWord}
    (p8_91:sieve S 0 [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_92:sieve S 0 [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_93:sieve S 0 [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_94:sieve S 0 [(28,28,19),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_95:sieve S 0 [(28,28,20),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_96:sieve S 0 [(28,28,21),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_97:sieve S 0 [(28,28,22),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_98:sieve S 0 [(28,28,23),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_99:sieve S 0 [(28,28,24),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_100:sieve S 0 [(28,28,25),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_101:sieve S 0 [(28,28,26),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_102:sieve S 0 [(28,28,27),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_103:sieve S 0 [(28,28,29),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_104:sieve S 0 [(28,28,30),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_105:sieve S 0 [(28,28,32),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_106:sieve S 0 [(28,28,34),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_107:sieve S 0 [(28,28,35),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_108:sieve S 0 [(28,28,42),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    : sieve S 3 [(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
  have p7_552 : sieve S 1 [(20,20,40),(14,6,20),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20,40}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_553 : sieve S 1 [(21,14,35),(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,35}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_554 : sieve S 1 [(21,21,42),(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,42}) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_555 : sieve S 1 [(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,18,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_91
  have p7_556 : sieve S 1 [(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_92
  have p7_557 : sieve S 1 [(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_93
  have p7_558 : sieve S 1 [(28,7,35),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,35}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_559 : sieve S 1 [(28,14,42),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,42}) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_560 : sieve S 1 [(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,56}) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,35),(28,28,42)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p8_94
    · exact p8_95
    · exact p8_96
    · exact p8_97
    · exact p8_98
    · exact p8_99
    · exact p8_100
    · exact p8_101
    · exact p8_102
    · exact p8_103
    · exact p8_104
    · exact p8_105
    · exact p8_106
    · exact p8_107
    · exact p8_108
  have p6_165 : sieve S 2 [(14,6,20),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20}) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(20,20,40)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p7_552
  have p6_166 : sieve S 2 [(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21}) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(21,14,35),(21,21,42)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact p7_553
    · exact p7_554
  have p6_167 : sieve S 2 [(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28}) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(14,14,18),(14,14,20),(14,14,21),(28,7,35),(28,14,42),(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p7_555
    · exact p7_556
    · exact p7_557
    · exact p7_558
    · exact p7_559
    · exact p7_560
  apply cut_state (D:={0,1,2,4,6,7,14}) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl [(14,6,20),(14,7,21),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact p6_165
  · exact p6_166
  · exact p6_167
#print axioms Stage53
end MF25.ChapterSix.Table56
end

-- Deficit.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
theorem always_card (l:GateWord) : (gatePivots l).card≤l.length+2 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    obtain ⟨a,b,z⟩:=t
    have hh:=Finset.card_insert_le z (gatePivots l)
    rw [gatePivots,List.length_cons];omega
theorem low_always {l:GateWord} {a:ℕ} (ha:a∈gatePivots l) (hp:0<a) :
    (lowInputs (gatePivots l) a).card≤l.length := by
  have hs : lowInputs (gatePivots l) a ⊆ ((gatePivots l).erase 0).erase a := by
    intro i hi
    obtain ⟨hi,hl,hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨hr.ne,Finset.mem_erase.mpr ⟨hl.ne',hi⟩⟩
  have he := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.ne',ha⟩),
      Finset.card_erase_of_mem (gate_zero l)] at he
  have hc:=always_card l;omega
theorem rate_cap {a b:ℕ} (z:ℕ) {l:GateWord} (ha:a∈gatePivots l)
    (hb:b∈gatePivots l) (hp:0<b) (ho:b≤a) :
    fee56 (gatePivots l) a b z ≤ 2*l.length := by
  apply (cost_basic ..).trans; apply (min_le_left ..).trans
  have a1:=low_always ha (hp.trans_le ho)
  have a2:=low_always hb hp;omega
theorem deficit (S:Finset GateWord) : ∀ {r l}, l.length+r=8 →
    cash l+l.length+9<l.length^2 → sieve S r l=true := by
  intro r;induction r with
  | zero =>
    intro l n h;have len:l.length=8:=by omega
    have hc:=always_card l
    have hf:=Finset.card_filter_le (gatePivots l) (fun i=>i≤56)
    rw [len] at h hc
    apply leaf_budget (n:=cash l) le_rfl
    omega
  | succ r ih =>
    intro l n h;rw [sieve,decide_eq_true_eq]
    intro a ha b hb hp ho z _ _ _ _
    have nxt:=rate_cap z ha hb hp ho
    apply ih
    · simp only [List.length_cons];omega
    · rw [cash,List.length_cons,add_sq];omega
theorem illegal_prefix (S:Finset GateWord) : ∀ (r:ℕ) {l}, gpK l=false → sieve S r l=true := by
  intro r;induction r with
  | zero => exact fun h=>leaf_bad h
  | succ r ih =>
    intro l h;rw [sieve,decide_eq_true_eq]
    intro a _ b _ _ _ z _ _ _ _;exact ih (bad_more (a,b,z) h)
#print axioms deficit
#print axioms illegal_prefix
end MF25.ChapterSix.Table56
end

-- LeafStage53.lean
section
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
private theorem C0 : cash [(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
private theorem F0 : fee56 {0,1,2,4,6,7,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,7,14,28} 14 14 18).trans (by decide +kernel)
private theorem C1 : cash [(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,7,14,28}) (by decide +kernel) C0 F0
private theorem F1 : fee56 {0,1,2,4,6,7,14,18,28} 28 28 56 ≤ 14 := (cost_basic {0,1,2,4,6,7,14,18,28} 28 28 56).trans (by decide +kernel)
private theorem C2 : cash [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,6,7,14,18,28}) (by decide +kernel) C1 F1
theorem L8_91 : sieve roster 0 [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C2 (by decide +kernel)
private theorem F2 : fee56 {0,1,2,4,6,7,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,7,14,28} 14 14 20).trans (by decide +kernel)
private theorem C3 : cash [(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,7,14,28}) (by decide +kernel) C0 F2
private theorem F3 : fee56 {0,1,2,4,6,7,14,20,28} 28 28 56 ≤ 14 := (cost_basic {0,1,2,4,6,7,14,20,28} 28 28 56).trans (by decide +kernel)
private theorem C4 : cash [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,7,14,20,28}) (by decide +kernel) C3 F3
theorem L8_92 : sieve roster 0 [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C4 (by decide +kernel)
theorem L8_93 : sieve roster 0 [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_94 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_95 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_96 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_97 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_98 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_99 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_100 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_101 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_102 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_103 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_104 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_105 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_106 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_107 : sieve roster 0 [(28,28,35),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_108 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms L8_108
end MF25.ChapterSix.Table56
end

-- Finished53.lean
section
namespace MF25.ChapterSix.Table56
theorem row5_53 : sieve roster 3 [(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := Stage53 L8_91 L8_92 L8_93 L8_94 L8_95 L8_96 L8_97 L8_98 L8_99 L8_100 L8_101 L8_102 L8_103 L8_104 L8_105 L8_106 L8_107 L8_108
#print axioms row5_53
end MF25.ChapterSix.Table56
end
