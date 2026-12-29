module

public import LogRank.SpectrumJoint

/-! The maximum over genuine submatrices of best perturbed decision-tree cost plus a rank-weighted error charge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

def Affordable (f : X → Y → Bool) (r c : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), ∃ (g : I → J → Bool) (b : ℕ),
      r*changes (fun i j => f (l i) (e j)) g ≤ b*(Fintype.card I*Fintype.card J) ∧
      price (detCommComplexity g) b ≤ c

def envelope (f : X → Y → Bool) (r : ℕ) := sInf {c | Affordable f r c}

omit [Fintype X] [Fintype Y] in
theorem enough (f : X → Y → Bool) (r d : ℕ) (hd : Computes f d) :
    Affordable f r (d+6) := by
  intro I J _ _ _ _ l e
  refine ⟨fun i j => f (l i) (e j),0,by simp [changes],?_⟩
  have hh := (hd.pullInputs l e).cost_le
  rw [price,show height 0 = 1 by decide]
  omega

omit [Fintype Y] in
theorem envelope_le (f : X → Y → Bool) (r : ℕ) :
    envelope f r ≤ detCommComplexity f + 6 :=
  Nat.sInf_le (s := {c | Affordable f r c}) (enough f r _ (computes_min f))

omit [Fintype Y] in
theorem affordable (f : X → Y → Bool) (r : ℕ) :
    Affordable f r (envelope f r) :=
  Nat.sInf_mem (s := {c | Affordable f r c}) ⟨_,enough f r _ (computes_min f)⟩

theorem Affordable.bound (h : Affordable f r c) (hr : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ Erasure.cost r c := by
  by_contra! hd
  obtain ⟨I,J,_,_,l,e,s,S,T,hs,hc⟩ := Erasure.core hr hd
  let _ := hc.left.nonempty.to_subtype
  let _ := hc.right.nonempty.to_subtype
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  obtain ⟨g,b,he,hb⟩ := h u v
  have hv := (Nat.mul_le_mul_right _ hs).trans he
  rw [Fintype.card_coe,Fintype.card_coe] at hv
  have ht := changed_depth hc Subset.rfl Subset.rfl (q := 0) (by simp) (by simp) g hv
  omega

theorem sandwich (hr : (commMatrix f).rank ≤ r) :
    envelope f r ≤ detCommComplexity f + 6 ∧
    detCommComplexity f ≤ height r*(envelope f r+height r)+3 :=
  ⟨envelope_le f r,Affordable.bound (affordable f r) hr⟩

end LogRank.Spectrum
