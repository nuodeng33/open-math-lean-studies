module

public import LogRank.SelectorClasses

/-! Two cliques with pairs of word vertices and coordinate probes.
Opposite word vertices never see each other. A probe in the
opposite clique can specify an arbitrary set of symbols. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}

abbrev Word (n q : ℕ) := Fin n → Fin q
abbrev Probe (n q : ℕ) := Fin n × (Fin q → Bool)
abbrev Point (n q : ℕ) := Bool × (Word n q ⊕ Probe n q)

def node (b : Bool) (w : Word n q) : Point n q := (b,Sum.inl w)
def probe (b : Bool) (i : Fin n) (z : Fin q → Bool) : Point n q := (!b,Sum.inr (i,z))

def across : Word n q ⊕ Probe n q → Word n q ⊕ Probe n q → Bool
  | .inl _, .inl _ => false
  | .inl w, .inr (i,z) => z (w i)
  | .inr (i,z), .inl w => z (w i)
  | .inr _, .inr _ => true

def graph (x y : Point n q) : Bool :=
  if x.1 = y.1 then true else across x.2 y.2

theorem symmetric (x y : Point n q) : graph x y = graph y x := by
  obtain ⟨b,u⟩ := x
  obtain ⟨c,v⟩ := y
  cases u <;> cases v <;> simp [graph,across,eq_comm]

theorem loops (x : Point n q) : graph x x = true := by simp [graph]

theorem two (n q : ℕ) : Clusters (graph (n := n) (q := q)) 2 := by
  let c := Fintype.equivFinOfCardEq (α := Bool) (n := 2) (by simp)
  refine ⟨fun x => c x.1,fun x y h => ?_⟩
  simp [graph,c.injective h]

theorem apart (u v : Word n q) : graph (node false u) (node true v) = false := rfl

theorem answer (b : Bool) (u : Word n q) (i : Fin n) (z : Fin q → Bool) :
    graph (node b u) (probe b i z) = z (u i) := by
  cases b <;> rfl

end LogRank.Contexts.Probes
