module

public import LogRank.RootSelectRows

/-! One selected set works for all subsequent row families and their individual subsets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {z : Matrix Y I ℝ} {S T : Finset Y}

variable [Fintype X] [Fintype U] [Fintype V]
  {P : X → Matrix I U ℝ} {Q : X → Matrix I V ℝ} {S₀ : X → Finset Y}


open PairLaw

def Test (z : Matrix Y I ℝ) (T : Finset Y) (n : ℕ) (ε δ : ℝ)
    (P : X → Matrix I U ℝ) (Q : X → Matrix I V ℝ)
    (S₀ : X → Finset Y) (s c : ℝ) : Prop :=
  let a := roots (view z T)
  (0 < s ∧ (s*(∑ i, a i) ≤ value z T ∨
      s*mean (fun x => RootPrice.first a (P x)) ≤ value z T)) ∧ 0 ≤ c ∧
  (∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1) ∧
  mean (fun x => ∑ v, ∑ u, (diagProbe a (Q x) u v)^2) ≤ c * value z T ∧
  (∀ x, Weaker (P x) (Q x)) ∧
  (∀ x, S₀ x ⊆ T ∧ (S₀ x).Nonempty ∧ T.card ≤ 2^n*(S₀ x).card) ∧
  (∀ x, small z T (P x) s ε (S₀ x)) ∧ 0 < δ ∧ 3*ε * (1+c) ≤ δ^6

theorem follow [Nonempty X] (h : Good z t T) (ht : 0 < t) (hz : Positive z T)
    (hq : 6*(1+(n:ℝ)) ≤ ε*t)
    (hr : Test z T n ε δ P Q S₀ s c) :
    RootPrice.budget (RootPrice.next (roots (view z T)) P) ≤ δ^2*value z T := by
  obtain ⟨⟨hs,hb⟩,hc,hm,hp,hw,hc₀,hs₀,hδ,he⟩ := hr
  obtain ⟨v,hv⟩ := rows_recovery h ht hz hs hc₀ hs₀
  refine decrease (aligned z T) (roots_nn _) hs hb hc hm hp hw hv hδ ?_
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ 1+c)).trans he
  linarith only [(div_le_iff₀ ht).mpr hq]

omit [Fintype X] [Fintype U] [Fintype V] in
theorem select (hS : S.Nonempty) (ht : 0 < t) (hl : 0 < l)
    (hz : ∀ T ⊆ S, T.Nonempty → l ≤ value z T) (hq : 6*(1+(n:ℝ)) ≤ ε*t) :
    ∃ T ⊆ S, T.Nonempty ∧
      log ((S.card:ℝ)/T.card) ≤ t * log (value z S/l) ∧
      ∀ {X U V : Type} [Fintype X] [Nonempty X] [Fintype U] [Fintype V]
        (P : X → Matrix I U ℝ) (Q : X → Matrix I V ℝ)
        (S₀ : X → Finset Y) (s c δ : ℝ), Test z T n ε δ P Q S₀ s c →
        RootPrice.budget (RootPrice.next (roots (view z T)) P) ≤ δ^2*value z T := by
  obtain ⟨T,hs,hn,hg,hc⟩ := choose hS ht.le hl hz
  have hh : Positive z T := fun B hb hB => hl.trans_le (hz B (hb.trans hs) hB)
  refine ⟨T,hs,hn,hc,?_⟩
  intro X U V _ _ _ _ P Q S₀ s c δ h
  exact follow hg ht hh hq h

end LogRank.RootSelect
