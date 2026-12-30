module

public import LogRank.BeaconChain
public import LogRank.TandemAsym

/-! Select the same marked columns at every update, then read all surviving entries exactly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

variable [Fintype X] [Fintype Z] [Fintype Y] [Nonempty X] [Nonempty Y]
  {G : X → Matrix I I ℝ} {z : X → Z → ℝ} {F : Matrix X I ℝ}
  {V : Y → I → ℝ} {P : X → Finset Y} {f : X → Y → Bool} {w : Bool} {h : ℕ}

theorem run (hn : Size H n) (hi : (Fintype.card I:ℝ) ≤ n)
    (hg : ∀ x, (G x).PosSemidef) (hh : ∀ x, (G x).trace ≤ n^6)
    (hm : ∀ x y, y ∈ P x → V y ⬝ᵥ G x *ᵥ V y ≤ n*(1/n^30))
    (hb : Bound G z n t) (ht : 0 ≤ t) (hd : 0 < d)
    (hz : ∀ i, 8*t*(z i ⬝ᵥ z i) ≤ d) (hw : 4*(Fintype.card Z+1)^d ≤ 2^h)
    (hp : ∀ x, Fintype.card Y ≤ 2^q*(P x).card) (hv : ∀ y, en (V y) ≤ n)
    (hf : ∀ i v, (F i ⬝ᵥ v)^2 ≤ v ⬝ᵥ G i *ᵥ v)
    (he : ∀ i y, F i ⬝ᵥ V y = if f i y = w then 0 else 1) :
    ∃ A : Finset X, ∃ B : Finset Y, Fintype.card X ≤ 2^(4*(10*H)*(1+h+q))*A.card ∧
      Fintype.card Y ≤ 2^(4*(10*H)*(1+q))*B.card ∧ ∀ x ∈ A, ∀ y ∈ B, f x y = w := by
  obtain ⟨step,hs,hi'⟩ := chain hn hi hg hh hm hb ht hd hz hw
  have hm' : 1 ≤ 10*H := by have := hn.height; omega
  obtain ⟨D,U,hU,hA,hB⟩ := Tandem.choose_asym P 1 step (live G n) (Reaches V n)
    hm' hp (live_zero hh) hs (init hn hv) hi'
  refine ⟨_,U,hA,hB,?_⟩
  intro x hx y hy
  have h := finish hn hg hf hU hx hy
  by_contra h'
  rw [he,ite_eq_right h',one_pow] at h
  exact (lt_irrefl _ h)

end LogRank.Beacon
