module

public import KhanSieve.Repeated
public import KhanSieve.PathCheck

/-! Every ordered pair of clean terminal products satisfies all search obstructions. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

theorem EndPair.closing (h : EndPair V D k e r z s v₀ p f g F G)
    (last : Last (insert z D) (k+1) n r F.natDegree G.natDegree x) :
    Closing (insert z D) (k+1) (e+fee D k f.natDegree g.natDegree z) r
      ⟨f.natDegree,g.natDegree,z⟩ F.natDegree G.natDegree := by
  refine ⟨h.drops last,?_,?_⟩
  · intro ht hz _ ha hb
    exact le_trans (Nat.add_le_add_left (show 1 ≤ 2+0 by decide) _)
      (h.repeated ht ha hb (Or.inl ⟨hz,rfl⟩))
  intro ht hr _ _ ha hb eq
  exact h.repeated (t := 2) ht ha hb (Or.inr ⟨hr,eq,rfl⟩)

theorem two_clean (hist : History b k V)
    (hf : Clean V f) (hg : Clean V g) (le : g.natDegree ≤ f.natDegree) (old : f*g ∉ V)
    (hF : Clean (adjoin V (f*g)) F) (hG : Clean (adjoin V (f*g)) G)
    (ord : G.natDegree ≤ F.natDegree) (fresh : F*G ∉ adjoin V (f*g))
    (hit : p ∈ adjoin (adjoin V (f*g)) (F*G)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hn : 9 ≤ k+1) (hm : k+1 ≤ 12) (big : (k+1)^2+(k+1) ≤ r) : False := by
  obtain ⟨D,e,s,v,h⟩ := history_path hist
  obtain ⟨z,t,h',ok⟩ := h.next hist hf hg le old
  have out : p ∉ adjoin V (f*g) := by
    intro mem
    have := h'.budget.upper mem hi
    omega
  obtain ⟨x,last⟩ := terminal h'.path.track h'.piv h'.field h'.cost
    (old_mem (unit_mem hist)) hF.mem hG.mem ord fresh hit out hd hi big
  have pair : EndPair V D k e r z s v p f g F G :=
    ⟨h,unit_mem hist,hf,hg,hF,hG,fresh,ok,hit,hd,hi,by omega,hn⟩
  exact path_contradiction h'.path last hn hm big (pair.closing last)

end
end MultiplicationBudget.KhanSieve
