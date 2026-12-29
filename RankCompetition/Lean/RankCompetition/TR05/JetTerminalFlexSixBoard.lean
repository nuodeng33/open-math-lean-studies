module

public import RankCompetition.TR05.JetTerminalFlexFiveAccept

/-!
Finite row data and their uniform enlargement for any number of rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Six

variable {A B C r n j w s m k u l x y a b g : ℕ}

open Five (Accept pack)

structure Board (A : ℕ) where
  n : Fin A → ℕ
  f : Fin A → Fin A
  back : Fin A → Fin A
  F : Fin A → Finset (Fin A)

namespace Board

variable (P : Board A)

def incoming (i : Fin A) : Finset (Fin A) := univ.filter fun h => P.f i ∈ P.F h

def cost (B : ℕ) (i : Fin A) := ∑ j ∈ P.F i, (B-P.n j-1)

def used (i : Fin A) := P.n (P.f i) + ∑ h ∈ P.incoming i, P.n h

def Wired : Prop := ∀ i, P.back (P.f i)=i ∧ P.f (P.back i)=i ∧
  P.f i ≠ i ∧ i ∉ P.F i ∧ P.f i ∉ P.F i

instance : Decidable P.Wired := by unfold Wired; infer_instance

def Fits (B C r : ℕ) : Prop :=
  P.Wired ∧ (∑ i, P.n i) = r ∧ A < r ∧
    ∀ i, Accept B C r (P.n i) (P.n (P.f i)) (P.cost B i) (P.used i)

instance (B C r : ℕ) : Decidable (P.Fits B C r) := by unfold Fits; infer_instance

theorem realize (h : P.Fits B C r) : ∃ D : Net (Fin A), D.Flexible B C r := by
  obtain ⟨hw,hc,hn,hs⟩ := h
  let e : Equiv.Perm (Fin A) := ⟨P.f,P.back,fun i => (hw i).1,fun i => (hw i).2.1⟩
  let D : Net (Fin A) := ⟨P.n,P.F,e⟩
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
    ∃ D : Net (Fin A), D.Flexible B C' r :=
  P.realize ⟨h.1,h.2.1,h.2.2.1,fun i => (h.2.2.2 i).mono hc⟩

def grow (x : ℕ) : Board A := {P with n := fun i => P.n i+x}

theorem grow_count (x : ℕ) : (∑ i, (P.grow x).n i) = (∑ i, P.n i)+A*x := by
  simp only [grow,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem grow_used (x : ℕ) (i : Fin A) (hg : (P.incoming i).card=g) :
    (P.grow x).used i = P.used i + (g+1)*x := by
  change P.n (P.f i)+x + (∑ j ∈ P.incoming i, (P.n j+x)) =
    P.n (P.f i)+(∑ j ∈ P.incoming i, P.n j)+(g+1)*x
  rw [sum_add_distrib,sum_const,smul_eq_mul,hg]
  ring

theorem grow_cost (x y : ℕ) (i : Fin A) (hg : (P.F i).card=g) (hb : ∀ j, P.n j < B) :
    (P.grow x).cost (B+x+y) i = P.cost B i + g*y := by
  have he (j : Fin A) : B+x+y-(P.n j+x)-1 = B-P.n j-1+y := by have := hb j; omega
  simp only [cost,grow,he,sum_add_distrib,sum_const,smul_eq_mul,hg]

end Board


end Six

end RankCompetition.TR05.Jet.Terminal
