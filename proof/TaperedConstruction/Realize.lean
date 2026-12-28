module

public import TaperedConstruction.Advance

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

namespace Widths
variable {ι : Type*} [Fintype ι] {p : Widths} {s r : ℕ} {V : Bank ι}
  {d : Request ι}

/-- All requested first variations are produced on a single circuit.
The budget here excludes preparation of fixed powers and final readout. -/
theorem Ready.realize (h : p.Ready s V) (hc : p.cap s ≤ r) (hd : p.Allowed s d) :
    ∃ W, Build r V (p.N s - p.w 0) W ∧ p.Prepared s W ∧ ∃ F, p.Carries s W F d := by
  induction s generalizing d with
  | zero =>
    rw [N,Nat.sub_self]
    refine ⟨V,.stay _,?_,?_⟩
    · intro t ht
      rw [Nat.eq_zero_of_le_zero ht]
      exact h.initial_available
    have each (i : ℕ) : ∃ P, i < p.w 0 →
        Usable V (p.cap 0) P ∧ origin P = 0 ∧ ∀ j, variation j P = d i j := by
      by_cases hi : i < p.w 0
      · obtain ⟨P,hp⟩ := inject (d i) (fun j => h.initial_available (hd i hi j))
        exact ⟨P,fun _ => hp⟩
      · exact ⟨0,fun hl => (hi hl).elim⟩
    choose P hp using each
    exact ⟨P,hp⟩
  | succ s ih =>
    obtain ⟨old,f,g,hs⟩ := hd.split
    obtain ⟨W,build,prep,P,hp⟩ := ih h.prev ((p.cap_mono (Nat.le_succ s)).trans hc) hs.prev
    obtain ⟨Z,hz,Y,hy⟩ := hs.execute (h.transport build.include) hc prep hp
    have newPrep := hy.source_available prep hz.include
    refine ⟨Z,.merge build hz ?_,newPrep,hs.finish hp hz.include hy
      (newPrep.reserve (h.transport (build.include.trans hz.include)))⟩
    rw [N]
    have := p.first_le s
    omega

def freeAllowed (p : Widths) (s : ℕ) (g : Request ι) : Prop :=
  ∀ i < p.w 0, ∀ j, g i j ∈ (p.dataAt (p.stop s i)).V

def freeCarries (p : Widths) (s : ℕ) (V : Bank ι) (G : ℕ → Formal ι) (g : Request ι) : Prop :=
  ∀ i < p.w 0, Usable V (p.cap (p.stop s i)) (G i) ∧ origin (G i) = 0 ∧
    ∀ j, variation j (G i) = g i j

theorem Ready.pairs (h : p.Ready s V) (hc : p.cap s ≤ r) (hd : p.Allowed s d)
    {g : Request ι} (hg : p.freeAllowed s g) :
    ∃ W, Build r V (p.N s - p.w 0) W ∧
      ∃ F G, p.Carries s W F d ∧ p.freeCarries s W G g := by
  obtain ⟨W,hw,prep,F,hf⟩ := h.realize hc hd
  have each (i : ℕ) : ∃ P, i < p.w 0 →
      Usable W (p.cap (p.stop s i)) P ∧ origin P = 0 ∧ ∀ j, variation j P = g i j := by
    by_cases hi : i < p.w 0
    · obtain ⟨P,hp⟩ := inject (g i) (fun j => prep _ (p.stop_le s i) (hg i hi j))
      exact ⟨P,fun _ => hp⟩
    · exact ⟨0,fun hl => (hi hl).elim⟩
  choose P hp using each
  exact ⟨W,hw,F,P,hf,hp⟩

end Widths
end
end MultiplicationBudget.TaperedConstruction
