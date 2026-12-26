import CutState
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
