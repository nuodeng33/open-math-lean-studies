module

public import LogRank.RelayUniform
public import LogRank.RelayStable

/-! The same family has an admissible matching completion and stable lower bounds on both colors in every admissible completion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread BlockLift

def Persistent (F : U → V → Bool) (m n : ℕ) :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (M : A → Word B → Bool)
    (l : U → A) (e : V → Word B), (∀ x y, M (l x) (e y) = F x y) →
    (commMatrix M).rank ≤ 2^n →
    ∃ E : Finset (Word B), 2^n*E.card < Fintype.card (Word B) ∧
      ∀ i ∉ E, Slice.Severe m (Periods.diff M i)

theorem examples :
    ∃ a p c N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ (r : ℕ) (U V : Type) (_ : Fintype U) (_ : Fintype V) (F : U → V → Bool),
        2^(2*m-4) ≤ r ∧ r ≤ 2^(131328*m+4) ∧
        r ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ a*r^p ∧
        m*m ≤ detCommComplexity F+3 ∧
        detCommComplexity F ≤ 8192*m*m+2+c*height r ∧
        Persistent F m r ∧ Match F r (8192*m*m+2+c*height r) := by
  obtain ⟨a,p,c,N,_,hu⟩ := uniform
  refine ⟨a,p,c,max N 16,fun m hn => ?_⟩
  have hm : 16 ≤ m := by omega
  obtain ⟨D,hD⟩ := switch_exists hm
  let f := Slice.original D
  let r := (commMatrix f).rank
  have hp : SwitchProfile m f := hD (fun _ => false) (fun _ => false)
  have hq : m*m ≤ r := (quadratic hm).trans hp.rank.1
  have hv : m ≤ m*m := Nat.le_mul_of_pos_left _ (by omega)
  have hr : N ≤ r := (le_max_left _ _).trans (hn.trans (hv.trans hq))
  obtain ⟨hl,hb,he,hg,_,hw⟩ := hu r hr f le_rfl
  have hx := Nat.add_le_add_right hp.depth.2 (c*height r)
  refine ⟨r,_,_,inferInstance,inferInstance,test f r,hp.rank.1,hp.rank.2,hl,hb,
    hp.depth.1.trans (Nat.add_le_add_right he _),hg.trans hx,?_,hw.1,hw.2.1,hw.2.2.1,
    fun i => (hw.2.2.2 i).trans hx⟩
  exact fun _ _ _ he ht => stable D hm hq he ht

end LogRank.Relay
