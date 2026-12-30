import IsoInvariantTriangular

/-! A first fundamental theorem below the determinant degree, including a fixed line. -/
namespace IsoInvariant

open Iso Finset
open scoped Classical

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

noncomputable def synthesis (α β : I → I → K) (c : Matching I → K) : Form K I :=
  ∑ σ, c σ • pairing α β σ

theorem synthesis_apply (α β : I → I → K) (c : Matching I → K) (z : I → X K) :
    synthesis α β c z = ∑ σ, c σ * monomial α β σ z := by
  simp only [synthesis, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, pairing_apply]

theorem synthesis_fixed (α β : I → I → K) (c : Matching I → K) :
    SOFixed (synthesis α β c) := by
  intro g _ hg z
  simp only [synthesis_apply, monomial, pair, act, hg]

theorem read_synthesis (α β : I → I → K) (c : Matching I → K) (e : I ↪ Axis)
    (τ : Matching I) :
    coeff (synthesis α β c) (probe e τ) = ∑ σ, c σ * readEntry e α β τ σ := by
  rw [coeff, synthesis_apply]
  rfl

theorem synthesis_injective (hc : Fintype.card I ≤ 20)
    (α β : I → I → K) (ha : ∀ i j, i < j → α i j ≠ 0) :
    Function.Injective (synthesis α β) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Axis)
    (show Fintype.card I ≤ 21 from hc.trans (by decide))
  intro c d he
  apply read_injective e α β ha
  funext τ
  exact (read_synthesis α β c e τ).symm.trans
    (by rw [he, read_synthesis]; rfl)

variable [CharZero K]

theorem expansion_form {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    (α β : I → I → K) (ha : ∀ i j, i < j → α i j ≠ 0) :
    ∃ c : Matching I → K, F = synthesis α β c := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Axis)
    (show Fintype.card I ≤ 21 from hc.trans (by decide))
  obtain ⟨c, hc'⟩ := interpolate e α β ha (fun τ => coeff F (probe e τ))
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply probe_zero _ hc e
  · intro τ
    have hm := (read_synthesis α β c e τ).trans (hc' τ)
    change coeff F (probe e τ) - coeff (synthesis α β c) (probe e τ) = 0
    exact sub_eq_zero.mpr hm.symm
  intro g hd hg z
  simp only [_root_.sub_apply, h g hd hg z, synthesis_fixed α β c g hd hg z]

/-- All line and primitive inputs can be used simultaneously. The scalar correction β can
be chosen separately on each potential edge, as can the nonzero normalization α. -/
theorem expansion {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    (α β : I → I → K) (ha : ∀ i j, i < j → α i j ≠ 0) :
    ∃ c : Matching I → K, ∀ z, F z = ∑ σ, c σ * monomial α β σ z := by
  obtain ⟨c, rfl⟩ := expansion_form h hc α β ha
  exact ⟨c, synthesis_apply α β c⟩

theorem expansion_unique {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    (α β : I → I → K) (ha : ∀ i j, i < j → α i j ≠ 0) :
    ∃! c : Matching I → K, ∀ z, F z = ∑ σ, c σ * monomial α β σ z := by
  obtain ⟨c, rfl⟩ := expansion_form h hc α β ha
  refine ⟨c, synthesis_apply α β c, ?_⟩
  intro d hd
  apply synthesis_injective hc α β ha
  ext z
  rw [hd, synthesis_apply]

theorem primitive_expansion {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20) :
    ∃ c : Matching I → K, ∀ z, F z = ∑ σ, c σ *
      ((∏ i ∈ edges σ, (z i).2 ⬝ᵥ (z (σ.val i)).2) * ∏ i ∈ gaps σ, (z i).1) := by
  obtain ⟨c, he⟩ := expansion h hc (fun _ _ => 1) (fun _ _ => 0) (by simp)
  exact ⟨c, by simpa [monomial, pair] using he⟩

end IsoInvariant
