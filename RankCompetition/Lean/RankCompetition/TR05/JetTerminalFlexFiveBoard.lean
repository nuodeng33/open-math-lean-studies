module

public import RankCompetition.TR05.JetTerminalFlexFiveAccept

/-!
The row lengths and two lists of destinations are finite data. Their incoming
counts can be checked directly before constructing a network.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

structure Board where
  n : Fin 5 → ℕ
  f : Fin 5 → Fin 5
  back : Fin 5 → Fin 5
  F : Fin 5 → Finset (Fin 5)

namespace Board

variable (P : Board)

def incoming (i : Fin 5) : Finset (Fin 5) := univ.filter fun h => P.f i ∈ P.F h

def cost (B : ℕ) (i : Fin 5) := ∑ j ∈ P.F i, (B-P.n j-1)

def used (i : Fin 5) := P.n (P.f i) + ∑ h ∈ P.incoming i, P.n h

def Wired : Prop := ∀ i, P.back (P.f i)=i ∧ P.f (P.back i)=i ∧
  P.f i ≠ i ∧ i ∉ P.F i ∧ P.f i ∉ P.F i

instance : Decidable P.Wired := by unfold Wired; infer_instance

def Fits (B C r : ℕ) : Prop :=
  P.Wired ∧ (∑ i, P.n i) = r ∧ 5 < r ∧
    ∀ i, Accept B C r (P.n i) (P.n (P.f i)) (P.cost B i) (P.used i)

instance (B C r : ℕ) : Decidable (P.Fits B C r) := by unfold Fits; infer_instance

theorem realize (h : P.Fits B C r) : ∃ D : Net (Fin 5), D.Flexible B C r := by
  obtain ⟨hw,hc,hn,hs⟩ := h
  let e : Equiv.Perm (Fin 5) := ⟨P.f,P.back,fun i => (hw i).1,fun i => (hw i).2.1⟩
  let D : Net (Fin 5) := ⟨P.n,P.F,e⟩
  have hi (i) : D.inputs i = P.incoming i := by
    ext j
    simp only [Net.inputs, incoming, mem_filter, mem_univ, true_and]
    rfl
  refine ⟨D,pack D hc (by rw [Fintype.card_fin]; exact hn)
    (fun i => (hw i).2.2.1) (fun i => (hw i).2.2.2.1) (fun i => (hw i).2.2.2.2) ?_⟩
  intro i
  rw [Net.slots,hi]
  exact hs i

theorem expand {C' : ℕ} (h : P.Fits B C r) (hc : C ≤ C') :
    ∃ D : Net (Fin 5), D.Flexible B C' r :=
  P.realize ⟨h.1,h.2.1,h.2.2.1,fun i => (h.2.2.2 i).mono hc⟩

def grow (x : ℕ) : Board := {P with n := fun i => P.n i+x}

theorem grow_count (x : ℕ) : (∑ i, (P.grow x).n i) = (∑ i, P.n i)+5*x := by
  simp only [grow,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem grow_used (x : ℕ) (i : Fin 5) (hg : (P.incoming i).card=g) :
    (P.grow x).used i = P.used i + (g+1)*x := by
  change P.n (P.f i)+x + (∑ j ∈ P.incoming i, (P.n j+x)) =
    P.n (P.f i)+(∑ j ∈ P.incoming i, P.n j)+(g+1)*x
  rw [sum_add_distrib,sum_const,smul_eq_mul,hg]
  ring

theorem grow_cost (x y : ℕ) (i : Fin 5) (hg : (P.F i).card=g) (hb : ∀ j, P.n j < B) :
    (P.grow x).cost (B+x+y) i = P.cost B i + g*y := by
  have he (j : Fin 5) : B+x+y-(P.n j+x)-1 = B-P.n j-1+y := by have := hb j; omega
  simp only [cost,grow,he,sum_add_distrib,sum_const,smul_eq_mul,hg]

end Board

end Five

end RankCompetition.TR05.Jet.Terminal
