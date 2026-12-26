import SignBudget.Model
open Polynomial SignBudget
namespace MF01.FourBoundary

theorem gapStep {S : Pool} {f g p : Poly} {n d : ℕ}
    (hn : 0 < n) (hd : d ≤ n)
    (h : ∀ q ∈ S, q.natDegree ≤ d ∨ q.natDegree = n)
    (hf : f ∈ S) (hg : g ∈ S) (hp : p ∈ step S f g) :
    p.natDegree ≤ n+d ∨ p.natDegree = n+n := by
  obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hp
  have bd (q : Poly) (hq : q ∈ S) : q.natDegree ≤ n := by
    rcases h q hq with hh|hh <;> omega
  have br := bd r hr
  rcases eq_or_ne a 0 with rfl|ha
  · left
    simpa using (show r.natDegree ≤ n+d by omega)
  rcases h f hf with ff|ff
  · left
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by have := bd g hg; omega))
    · omega
  rcases h g hg with gg|gg
  · left
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · omega
  · right
    have hf0 : f ≠ 0 := by intro e; simp [e] at ff; omega
    have hg0 : g ≠ 0 := by intro e; simp [e] at gg; omega
    have hfg : (f*g).natDegree = n+n := by rw [natDegree_mul hf0 hg0,ff,gg]
    have hC : (C a*(f*g)).natDegree = n+n := by
      rw [natDegree_C_mul (by exact ha), hfg]
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega : r.natDegree < (C a*(f*g)).natDegree), hC]

theorem classifiedStep {S : Pool} {f g : Poly} {n d : ℕ}
    (hn : 0 < n) (hd : d ≤ n)
    (h : ∀ q ∈ S, q.natDegree ≤ d ∨ q.natDegree = n)
    (hf : f ∈ S) (hg : g ∈ S) :
    (∀ q ∈ step S f g, q.natDegree ≤ n+d) ∨
    (∀ q ∈ step S f g, q.natDegree ≤ n ∨ q.natDegree = n+n) := by
  have bd (q : Poly) (hq : q ∈ S) : q.natDegree ≤ n := by
    rcases h q hq with hh|hh <;> omega
  rcases gapStep hn hd h hf hg (made S f g) with hlow|hhigh
  · left
    intro q hq
    obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hq
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hlow)
      (by have := bd r hr; omega))
  · right
    intro q hq
    obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hq
    by_cases ha : a = 0
    · left
      simpa [ha] using bd r hr
    right
    have hC : (C a * (f*g)).natDegree = n+n := by rw [natDegree_C_mul ha,hhigh]
    rw [natDegree_add_eq_left_of_natDegree_lt (by have := bd r hr; omega :
      r.natDegree < (C a*(f*g)).natDegree),hC]

theorem badStep {S : Pool} {f g : Poly} {d : ℕ} (h : ∀ q ∈ S, q.natDegree ≤ d)
    (hf : f ∈ S) (hg : g ∈ S) : ∀ q ∈ step S f g, q.natDegree ≤ d+d := by
  intro q hq
  obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hq
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans (Nat.add_le_add (h f hf) (h g hg)))) (by have := h r hr; omega))

theorem one_class {S : Pool} (h1 : Built 1 S) :
    ∀ q ∈ S, q.natDegree ≤ 1 ∨ q.natDegree = 2 := by
  intro q hq
  have bb := h1.bound hq
  norm_num at bb
  omega

theorem original_four_degree_gap {p : Poly} (hp : Feasible 4 p) :
    p.natDegree ≤ 12 ∨ p.natDegree = 16 := by
  obtain ⟨S,hS,hp⟩ := hp
  cases hS with
  | gate h3 hf4 hg4 =>
    cases h3 with
    | gate h2 hf3 hg3 =>
      cases h2 with
      | gate h1 hf2 hg2 =>
        have h1c := one_class h1
        rcases classifiedStep (n:=2) (d:=1) (by decide) (by decide) h1c hf2 hg2 with h2bad|h2good
        · left
          exact badStep (badStep h2bad hf3 hg3) hf4 hg4 p hp
        · rcases classifiedStep (n:=4) (d:=2) (by decide) (by decide) h2good hf3 hg3 with h3bad|h3good
          · left
            exact badStep h3bad hf4 hg4 p hp
          · exact gapStep (n:=8) (d:=4) (by decide) (by decide) h3good hf4 hg4 hp

#print axioms original_four_degree_gap
end MF01.FourBoundary
