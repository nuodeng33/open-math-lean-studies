import KSFinalUcRead

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

variable {L : ℕ} {v : Fin N→Tag r→ℕ} {ε : ℝ} {j : ℕ}

def physical (W : Tag r→Word) (L : ℕ) (v : Fin N→Tag r→ℕ) (ε : ℝ) :=
  accepts (r+2) (fun i => target W L (v i)) (fun _ => price r L) ε

def mixed (v : Fin N→Tag r→ℕ) (ε : ℝ) (d : Mix r) (i : Fin N) := loss d (v i)≤ε

def pure (v : Fin N→Tag r→ℕ) (k : Tag r) (i : Fin N) := v i k=0

theorem simultaneous (h : Team r W) (hv : ∀ i,total (v i)≤L) (I : Finset (Fin N)) :
    (∃ p,∀ i∈I, physical W L v ε p i) ↔ (∃ d,∀ i∈I, mixed v ε d i) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨normalized h p,fun i hi => discounted h (hv i) p (hp i hi)⟩
  rintro ⟨d,hd⟩
  exact ⟨weighted d,fun i hi => (active h (hv i) ε d).mpr (hd i hi)⟩

theorem common (h : Team r W) (hv : ∀ i,total (v i)≤L) (I : Finset (Fin N)) :
    (∃ p,∀ i∈I, physical W L v 0 p i) ↔ (∃ k,∀ i∈I, pure v k i) := by
  rw [simultaneous h hv]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨k,hk⟩ := some_column d
    exact ⟨k,fun i hi => no_loss _ (hd i hi) hk⟩
  rintro ⟨k,hk⟩
  refine ⟨pointMass k,?_⟩
  intro i hi
  rw [mixed,loss_single,show v i k=0 from hk i hi,Nat.cast_zero]

open SpectralMenu

theorem pass {P Q : Type} {F : P→Fin N→Prop} {G : Q→Fin N→Prop}
    (h : ∀ p,∃ q,∀ i,F p i→G q i) (hg : Covers F j) : Covers G j := by
  choose q hq using h
  obtain ⟨T,ht,hh,he⟩ := hg
  refine ⟨T.image q,ht.image _,Finset.card_image_le.trans hh,?_⟩
  intro i
  obtain ⟨p,hp,hi⟩ := he i
  exact ⟨q p,Finset.mem_image_of_mem _ hp,hq p i hi⟩

theorem cover_game (h : Team r W) (hv : ∀ i,total (v i)≤L) :
    Covers (physical W L v ε) j ↔ Covers (mixed v ε) j :=
  ⟨pass fun p => ⟨normalized h p,fun i => discounted h (hv i) p⟩,
   pass fun d => ⟨weighted d,fun i => (active h (hv i) ε d).mpr⟩⟩

theorem cover_zero (h : Team r W) (hv : ∀ i,total (v i)≤L) :
    Covers (physical W L v 0) j ↔ Covers (pure v) j := by
  rw [cover_game h hv]
  constructor
  · apply pass
    intro d
    obtain ⟨k,hk⟩ := some_column d
    exact ⟨k,fun i hi => no_loss _ hi hk⟩
  apply pass
  intro k
  refine ⟨pointMass k,?_⟩
  intro i hi
  rw [mixed,loss_single,show v i k=0 from hi,Nat.cast_zero]

end UniversalCost
end
end KSFinal
