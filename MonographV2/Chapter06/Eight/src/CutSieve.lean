import Roster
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
