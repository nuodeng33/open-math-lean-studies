import AxesPerp

namespace KSAxes
open Matrix Module
variable {K I : Type} [Field K] [Fintype I]

/-- On one side, any invariant column space with independent columns
has nondegenerate Gram matrix. -/
def Clean (Q F : Matrix I I K) : Prop :=
  ∀ (m : ℕ) (L : Matrix I (Fin m) K), Function.Injective L.mulVec →
    Preserves F L → (form Q L).det ≠ 0

/-- A list, possibly larger than required, containing all nondegenerate
invariant restrictions of order m. -/
def Covers (Q F : Matrix I I K) (m : ℕ) (s : Set K) : Prop :=
  ∀ (L : Matrix I (Fin m) K) (A : Matrix (Fin m) (Fin m) K),
    F * L = L * A → (form Q L).det ≠ 0 → gap A ∈ s

def Separate (Q F G : Matrix I I K) (m : ℕ) : Prop :=
  ∃ s t : Set K, Covers Q F m s ∧ Covers Q G m t ∧
    ∀ x ∈ s, ∀ y ∈ t, ¬SameClass x y

theorem forbid [CharZero K] (Q F G : Matrix I I K) (U V : Matrix Unit I K)
    (m : ℕ) (L : Matrix I (Fin m) K)
    (hs : Qᵀ = Q) (hf : Fᵀ * Q * F = Q) (hg : Gᵀ * Q * G = Q)
    (hu : Detect F U) (hv : Detect G V) (hr : Clean Q F)
    (he : Even m) (h : Separate Q F G m) (hi : Function.Injective L.mulVec)
    (ha : Preserves F L) (hb : Preserves G L) : False := by
  obtain ⟨s,t,hsa,htb,hd⟩ := h
  have hn := hr _ _ hi ha
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  have e : Even (Fintype.card (Fin m)) := by simpa only [Fintype.card_fin] using he
  obtain ⟨na,da⟩ := regularChart Q F U L A e hs hf hu ha hn
  obtain ⟨nb,db⟩ := regularChart Q G V L B e hs hg hv hb hn
  exact hd _ (hsa L A ha hn) _ (htb L B hb hn) (sameGap _ _ _ (formSym Q L hs) hn
    (chart Q F L A hf ha) (chart Q G L B hg hb) da db na nb)

end KSAxes
