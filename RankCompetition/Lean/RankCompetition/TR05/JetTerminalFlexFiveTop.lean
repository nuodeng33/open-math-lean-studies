module

public import RankCompetition.TR05.JetTerminalFlexFivePeak

/-!
Both terminal tests follow from k times the available right width covering
the row length. A longer terminal width pays for the one residual motion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

namespace Peak

variable (P : Peak B C r)
include P

theorem room (i : Fin 5) :
    2 ≤ (route r).gap C i ∧ (route r).n i ≤ P.k * (route r).gap C i := by
  let D := route r
  have hr := P.right
  have hh := P.length
  have hd := P.size
  have hk := P.large
  have hs : D.n i+D.n (D.f i)+D.slots i=r := slots i
  have he : 3*P.k ≤ D.n i+2 := (P.limits i).2.2.2.2
  have hj : P.m ≤ D.n i+1 := (P.limits i).2.2.2.1
  have hl : D.n i+4 ≤ D.gap C i + 3*P.k := by unfold Net.gap; omega
  have hlow : 2 ≤ D.gap C i := by omega
  change 2 ≤ D.gap C i ∧ D.n i ≤ P.k * D.gap C i
  refine ⟨hlow,?_⟩
  rcases eq_or_lt_of_le hk with h|h
  · rw [← h] at hl ⊢
    omega
  have ht : 3 ≤ D.gap C i := by
    by_cases ht : P.d ≤ 1
    · have := P.extra h ht
      unfold Net.gap
      omega
    unfold Net.gap
    omega
  have he' : P.k-1+1=P.k := by omega
  nlinarith only [hl,he',Nat.mul_le_mul_right (P.k-1) ht,congrArg (·*D.gap C i) he']

theorem ready (i : Fin 5) : Four.Ready (route r) B C i := by
  let D := route r
  have ha : 3 ≤ 5 := by decide
  have hd : D.f i ≠ i := Duo.distinct ha i
  have ho : ∀ j, j ∉ D.F j := Last.own ha r
  have hf : D.f i ∉ D.F i := Last.other ha r i
  have hp := P.large
  have hb := P.middle
  have hs := P.size
  have he := P.length
  have ht : 5*B+2=r+5+B+(P.k-1) := by omega
  have hc := Last.sum_cost D i hd (ho i) hf (Last.keep ha r i) (count r)
    (fun j => (P.limits j).2.1) (s:=P.k-1) (by rw [Fintype.card_fin]; exact ht)
  have h₁ : D.n (D.f i) ≤ P.m ∧ P.m ≤ D.n (D.f i)+1 := by
    have h := P.limits (D.f i)
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  have h₂ : D.n i ≤ P.m := (P.limits i).2.2.1
  have h₃ : D.n i+D.n (D.f i)+D.slots i=r := slots i
  have h₄ : 3*P.k ≤ D.n i+2 := (P.limits i).2.2.2.2
  have h₅ := Four.idle_eq D i hd hf (ho (D.f i)) (m:=0)
    (by rw [add_zero,h₃]; exact (count r).symm)
  have hu : D.rem B i+D.n (D.f i)=P.m := by unfold Net.rem; omega
  have hu' : D.rem B i=0 ∨ D.rem B i=1 := by omega
  change Four.Ready D B C i
  refine ⟨by omega,?_,by omega,.inl (by omega),?_⟩
  · unfold Net.low
    omega
  · rw [h₅,add_zero]
    have hg : 2 ≤ D.gap C i ∧ D.n i ≤ P.k * D.gap C i := P.room i
    rcases hu' with h|h
    · rw [h,Four.fee,ite_eq_left rfl,show B-D.n (D.f i)=P.k by omega]
      exact hg.2
    · rw [h,Four.fee,ite_eq_right (by decide : 1≠0),mul_one,
        show B-D.n (D.f i)=P.k+1 by omega,add_mul,one_mul]
      omega

end Peak

theorem three (hb : 5 ≤ B) (hr : C < r) (hd : r*(B+C+3) ≤ 5*B*C)
    (hl : 15*B-10 ≤ 4*r) (hu : 4*r < 15*B-5) (hc : B ≤ C) :
    ∃ D : Net (Fin 5), D.Flexible B C r := by
  obtain ⟨P⟩ := peak hb hr hd hl hu
  have ha : 3 ≤ 5 := by decide
  exact ⟨Peak.route r,Four.pack _ (Peak.count r) (by rw [Fintype.card_fin];omega)
    (fun i => (P.limits i).1) (fun i => (P.limits i).2.1) (Duo.distinct ha)
    (Last.own ha r) (Last.other ha r) P.ready⟩

end Five

end RankCompetition.TR05.Jet.Terminal
