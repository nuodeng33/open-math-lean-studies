module

public import LogRank.SlotMoveLoss
public import LogRank.SlotEntropyBound

/-! Select conditional square roots for all coordinates with a single total entropy charge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

open SlotTable PairLaw
variable {D : Type} [Fintype D] [Nonempty D] [Fintype I] [Fintype J]

abbrev Words (m : ℕ) (D : Type) := Fin m → D

def side (P : Matrix (Input m D) I ℝ) (p : Fin m) : Matrix (Words m D) I ℝ :=
  P.submatrix (fun u => (p,u)) id

structure Read (P : Matrix (Words m D) I ℝ) (q : Fin m) (R : D → Matrix I I ℝ) : Prop where
  positive : ∀ i, (R i).PosSemidef
  recover : ∃ e : D → Words m D → Words m D, (∀ d u, e d u q = d) ∧
    ∀ d, R d * R d = (Fintype.card (Words m D) : ℝ)⁻¹ •
      ((P.submatrix (e d) id)ᵀ * (P.submatrix (e d) id))

theorem Read.unit {P : Matrix (Words m D) I ℝ} {q : Fin m} {R : D → Matrix I I ℝ}
    (h : Read P q R) (hu : ∀ x, P x ⬝ᵥ P x = 1) (i : D) :
    stack R i ⬝ᵥ stack R i = 1 := by
  obtain ⟨e,_,he⟩ := h.recover
  exact stack_norm _ (h.positive i) (he i) (fun x => hu (e i x))

omit [Nonempty D] in
theorem fixed {P : Matrix (Input m D) I ℝ} {Q : Matrix (Input m D) J ℝ}
    {H : D → D → Bool} (hl : Lift (Paths.signed (table m H)) P Q t) (ht : 0 ≤ t)
    {p q : Fin m} {R : D → Matrix I I ℝ} {T : D → Matrix J J ℝ}
    (hp : Read (side P p) q R) (hq : Read (side Q q) p T) :
    Lift (Paths.signed H) (stack R) (stack T) t := by
  obtain ⟨e,he,hr⟩ := hp.recover
  obtain ⟨g,hg,hs⟩ := hq.recover
  have h₀ : Lift (fun u v : Words m D => Paths.signed H (u q) (v p))
      (side P p) (side Q q) t :=
    ProductRate.pull hl (fun u => (p,u)) (fun v => (q,v))
  have h₁ : Lift (fun i (v : Words m D) => Paths.signed H i (v p))
      (stack R) (side Q q) t :=
    shift e h₀ ht hp.positive hr (by intro a u y; simp only [he])
  apply mirror (F := Function.swap (Paths.signed H))
  exact shift g (mirror h₁) ht hq.positive hs (by intro a u y; simp only [Function.swap,hg])

theorem read_side {P : Matrix (Input m D) I ℝ} (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (hr : P.rank ≤ 2^k) (p : Fin m) :
    ∃ R : Fin m → D → Matrix I I ℝ, (∀ q, Read (side P p) q (R q)) ∧
      (∑ q, (1 - agreement (stack (R q)))) ≤ 2*(1+(k:ℝ)) := by
  obtain ⟨e,T,he,hT,ht,hl⟩ := SlotEntropy.bound (side P p)
    (fun u => hp (p,u)) ((rank_submatrix_le P _ _).trans hr)
  refine ⟨T,fun q => ⟨hT q,e q,he q,ht q⟩,?_⟩
  simpa only [fun q => trace_agreement (hT q)] using hl

end LogRank.SlotMove
