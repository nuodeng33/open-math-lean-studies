module

public import LogRank.FoldWord
public import LogRank.DriftRoute
public import LogRank.FoldSumWords
public import LogRank.FoldSumCosts

/-! Combine two alphabets with common coordinates while retaining exact word and cost identities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

open Compression

variable {X Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {G : ℕ}
    {u : V → ℕ} {v : I → ℕ} {p : X → V → ℝ} {q : X → I → ℝ}

theorem glue_exact (e : Z ↪ V) (f : Z ↪ I) (hu : RangeOK u G) (hv : RangeOK v G)
    (hw : ∀ a, u (e a) = v (f a)) (hz : ∀ x a, p x (e a) = q x (f a)) (B c b : ℕ) :
    ∃ (A : Type) (_inst : Fintype A) (s : A → ℕ) (r : X → A → ℝ) (i : V ↪ A) (j : I ↪ A),
      RangeOK s G ∧ (∀ a, s (i a) = u a) ∧ (∀ a, s (j a) = v a) ∧
      (∀ x a, r x (i a) = p x a) ∧ (∀ x a, r x (j a) = q x a) ∧
      e.trans i = f.trans j ∧ (∀ d, (inject d j)ᵀ * inject d i = inject d f * (inject d e)ᵀ) ∧
      (∑ a, letterMass B c s r a) + (∑ a, letterMass B c v q (f a)) =
        (∑ a, letterMass B c u p a) + (∑ a, letterMass B c v q a) ∧
      (∀ x, en (WeightToll.bill b G s (r x)) +
        en (WeightToll.bill b G (v ∘ f) (q x ∘ f)) =
        en (WeightToll.bill b G u (p x)) + en (WeightToll.bill b G v (q x))) := by
  exact ⟨V ⊕ Amalgam.Extra f,inferInstance,Amalgam.combine f u v,Amalgam.chart f p q,
    Amalgam.left V f,Amalgam.right e f,Amalgam.range f hu hv,fun _ => rfl,
    Amalgam.combine_right hw,fun _ _ => rfl,fun x => Amalgam.combine_right (hz x),
    Amalgam.shared e f,Amalgam.intersection e f,Amalgam.mass_exact f p q u v B c,
    fun x => Amalgam.bill_exact f (p x) (q x) u v b G⟩

theorem glue (e : Z ↪ V) (f : Z ↪ I) (hu : RangeOK u G) (hv : RangeOK v G)
    (hw : ∀ a, u (e a) = v (f a)) (hz : ∀ x a, p x (e a) = q x (f a)) (B c b : ℕ) :
    ∃ (A : Type) (_inst : Fintype A) (s : A → ℕ) (r : X → A → ℝ) (i : V ↪ A) (j : I ↪ A),
      RangeOK s G ∧ (∀ a, s (i a) = u a) ∧ (∀ a, s (j a) = v a) ∧
      (∀ x a, r x (i a) = p x a) ∧ (∀ x a, r x (j a) = q x a) ∧
      e.trans i = f.trans j ∧ (∀ d, (inject d j)ᵀ * inject d i = inject d f * (inject d e)ᵀ) ∧
      (∑ a, letterMass B c s r a) ≤
        (∑ a, letterMass B c u p a) + (∑ a, letterMass B c v q a) ∧
      (∀ x, en (WeightToll.bill b G s (r x)) ≤
        en (WeightToll.bill b G u (p x)) + en (WeightToll.bill b G v (q x))) := by
  obtain ⟨A,inst,s,r,i,j,hs,hi,hj,hr,hq,he,hd,hm,hb⟩ :=
    glue_exact e f hu hv hw hz B c b
  refine ⟨A,inst,s,r,i,j,hs,hi,hj,hr,hq,he,hd,?_,?_⟩
  · exact (le_add_of_nonneg_right (sum_nonneg fun a _ =>
      letter_mass_nn B c v q (f a))).trans_eq hm
  exact fun x => (le_add_of_nonneg_right (en_nn _)).trans_eq (hb x)

end LogRank.Fold
