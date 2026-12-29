module

public import LogRank.SliceGap

/-! Almost all public changes have a stable two-color gap even with any fixed sublinear power of the tested rank as extra rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


open BlockLift

def Persistent [Fintype Y] (m n s : ℕ) (F : X → Y → Bool) : Prop :=
  ∀ {A B I : Type} [Fintype A] [Fintype B] [Fintype I] (M : A → B → Bool)
    (l : X → A) (e : Y → B) (T : I → B → B), Common T →
    (∀ x y, M (l x) (e y) = F x y) →
    ((commMatrix M).rank - (commMatrix F).rank)^(n+3) ≤ (commMatrix F).rank^n →
    ∃ E : Finset I, 2^s * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, Severe m (Translates.change (T i) M)

theorem examples (hm : 16 ≤ m) (n : ℕ) :
    ∃ (r : ℕ) (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
      2^(2*m-4) ≤ r ∧ r ≤ 2^(131328*m+4) ∧
      r ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ wide r^(n+3) ∧
      m*m ≤ detCommComplexity F + 3 ∧
      detCommComplexity F ≤ 8192*m*m+2+cost r n ∧
      Persistent m n (wide r) F := by
  obtain ⟨D,hD⟩ := switch_exists hm
  let f := original D
  let r := (commMatrix f).rank
  have hp : SwitchProfile m f := hD (fun _ => false) (fun _ => false)
  obtain ⟨X,Y,hX,hY,F,hr,hb,hl,hc,h⟩ := all_tables f n
  refine ⟨r,X,Y,hX,hY,F,hp.rank.1,hp.rank.2,hr,hb,
    hp.depth.1.trans (Nat.add_le_add_right hl _),
    hc.trans (Nat.add_le_add_right hp.depth.2 _),?_⟩
  intro A B I _ _ _ M l e T ht he hu
  obtain ⟨E,hs,hv⟩ := h M l e T ht he hu
  exact ⟨E,hs,fun i hi => severe D rfl hm (hv i hi)⟩

end LogRank.Slice
