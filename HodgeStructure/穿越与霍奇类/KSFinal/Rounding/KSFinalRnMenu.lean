import KSFinalRnSharp

namespace KSFinal
noncomputable section
namespace Rounding
open SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

open SpectralMenu

variable {N j : ℕ} {S : Fin N → Word} {n : Fin N → ℕ} {ε : ℝ}

def accepts (a : ℕ) (S : Fin N→Word) (n : Fin N→ℕ) (ε : ℝ)
    (p : Price a) (i : Fin N) := close p ε (S i) (n i)

theorem incidence (a : ℕ) (S : Fin N→Word) (n : Fin N→ℕ) (ε : ℝ) (i : Fin N) :
    IsClosed {p | accepts a S n ε p i} :=
  isClosed_le continuous_const ((SurfaceBridge.point _).add continuous_const)

theorem substitute (hb : ∀ i, Best a (S i) (n i)) (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε)
    (p : Price a) : ∃ q : Price a, ∀ i, accepts a S n ε p i → accepts a S n 0 q i := by
  let I := Finset.univ.filter (accepts a S n ε p)
  have hp : ∀ i∈I, close p ε (S i) (n i) := fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨q,hq⟩ := legalize hp he hn (fun i _ => hb i)
  refine ⟨q,?_⟩
  intro i hi
  have hx := hq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  rw [accepts,close,hx,add_zero]

theorem covers_same (hb : ∀ i, Best a (S i) (n i)) (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε) :
    Covers (accepts a S n ε) j ↔ Covers (accepts a S n 0) j := by
  constructor
  · rintro ⟨T,hT,hc,hh⟩
    choose q hq using substitute hb he hn
    refine ⟨T.image q,hT.image _,Finset.card_image_le.trans hc,?_⟩
    intro i
    obtain ⟨p,hp,hx⟩ := hh i
    exact ⟨q p,Finset.mem_image_of_mem _ hp,hq p i hx⟩
  rintro ⟨T,hT,hc,hh⟩
  refine ⟨T,hT,hc,?_⟩
  intro i
  obtain ⟨p,hp,hx⟩ := hh i
  refine ⟨p,hp,?_⟩
  unfold accepts close at hx ⊢
  linarith

theorem stable (hb : ∀ i, Best a (S i) (n i)) (he : (max 2 a:ℕ)*ε<1) (hn : 0≤ε)
    (hN : 0<N) (hj : 0<j) :
    Intrinsic (accepts a S n ε) j (if Covers (accepts a S n 0) j then 0 else 1) := by
  have : Nonempty (Price a) := SurfaceBridge.inhabited _
  exact intrinsic_of_iff _ hN hj (incidence _ _ _ _) (covers_same hb he hn)

end Rounding
end
end KSFinal
