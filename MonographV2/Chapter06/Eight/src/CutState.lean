import CutSieve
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
