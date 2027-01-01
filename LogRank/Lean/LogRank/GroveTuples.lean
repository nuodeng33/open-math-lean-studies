module

public import LogRank.GroveDot

/-! One set handles all ordered tuples and all auxiliary vectors. No dimension or contractivity condition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


def Output (x : X → H → ℝ) (V : Finset X) (J : Type) [Fintype J] (m : ℕ)
    (z : Deck H J m → ℝ) : Prop :=
  ∃ (i : ℕ → X) (v : J → ℝ), Uses V m i ∧ en v ≤ 1 ∧ z = branch x i v m

theorem product_cuts (h : SeparatedTail U x η ε) (ha : 0 ≤ η) :
    Cuts U (m*ε) (η^m) (fun V => Output x V J m) := by
  rintro V hV u ⟨i,v,hi,hv,rfl⟩
  obtain ⟨W,hw,hsize,hh⟩ := remove h hV hi
  refine ⟨product_unit h.1 (fun l hl => hV (hi l hl)) hv,W,hw,hsize,?_⟩
  rintro _ ⟨j,t,hj,ht,rfl⟩
  exact product_dot ha (hh j hj) hv ht

theorem all_tuples (h : SeparatedTail U x η ε) (ha : 0 ≤ η) (he : 0 ≤ ε)
    (hb : 0 < b) (Q : Matrix Z (Deck H J m) ℝ) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ b * (m * ε) ∧
      ∀ i : ℕ → X, Uses V m i → ∀ v : J → ℝ, en v ≤ 1 →
        test Q (branch x i v m) ≤ (1/(b:ℝ) + η^m) * Angle.mass Q := by
  have hm : ∀ V ⊆ U, ∀ W ⊆ V, ∀ u, Output x W J m u → Output x V J m u := by
    rintro V _ W hw _ ⟨i,v,hi,hv,rfl⟩
    exact ⟨i,v,fun l hl => hw (hi l hl),hv,rfl⟩
  obtain ⟨V,hV,hsize,hs⟩ := cut (product_cuts h ha) hm (by positivity) (by positivity) hb Q
  exact ⟨V,hV,hsize,fun i hi v hv => hs _ ⟨i,v,hi,hv,rfl⟩⟩

end LogRank.Grove
