module

public import FixedXC.Palette
public import FixedXC.RankReduction

/-!
Rapid extraction with one simultaneous Ramsey bound, including rank drops.
First choose the common sample, then select a basis of its column span.
The selected coordinates have the same comparison bits on every tuple.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open Thinning
variable {n r k m : ℕ}

namespace Thinning

theorem column_basis (P : Fin n → Row r) :
    ∃ (k : ℕ) (_ : k ≤ r) (a : Fin k → Fin r),
      (Matrix.of (projectRows P a)).rank = k ∧
      ∀ w : Row r, ∃ c : Row k, ∀ i,
        (∑ j, P i j * w j) = ∑ j, projectRows P a i j * c j := by
  classical
  obtain ⟨κ, b, hb, heq, hi⟩ := exists_linearIndependent' ℝ (Matrix.of P).col
  let _ := Fintype.ofInjective b hb
  let k := Fintype.card κ
  let g : Fin k ≃ κ := (Fintype.equivFin κ).symm
  let a := b ∘ g
  let B := Matrix.of (projectRows P a)
  have hk : k ≤ r := by simpa [k] using Fintype.card_le_of_injective b hb
  have hs : Submodule.span ℝ (Set.range B.col) =
      Submodule.span ℝ (Set.range (Matrix.of P).col) := by
    change Submodule.span ℝ (Set.range (((Matrix.of P).col ∘ b) ∘ g)) = _
    rw [Function.Surjective.range_comp g.surjective]
    exact heq
  refine ⟨k,hk,a,?_,fun w ↦ ?_⟩
  · have hl : LinearIndependent ℝ B.col := hi.comp g g.injective
    exact (Matrix.finrank_span_range_col B).symm.trans
      ((finrank_span_eq_card hl).trans (Fintype.card_fin _))
  · have hmem : (Matrix.of P).mulVec w ∈ LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin, hs, ← Matrix.range_mulVecLin]
      exact ⟨w, rfl⟩
    obtain ⟨c,hc⟩ := hmem
    exact ⟨c, fun i ↦ (congrFun hc i).symm⟩

theorem ranked {P : Fin n → Row r} (hP : UniformRank P) (hk : k ≤ r)
    {a : Fin k → Fin r} (hb : (Matrix.of (projectRows P a)).rank = k)
    (u : Wide k m ↪o Fin n) :
    ∃ σ : ℝ, σ ≠ 0 ∧ Oriented (projectRows P a ∘ u) σ ∧ Stable (projectRows P a ∘ u) := by
  obtain ⟨ho, hs⟩ := hP k hk a
  obtain ⟨t, ht⟩ := ordered_minor_of_full_rank (projectRows P a) hb
  rcases orientation (projectRows P a ∘ u) (fun i j ↦ ho (i.trans u) (j.trans u)) with
    hz | ⟨σ, hσ, h⟩
  · let f := Fin.castLEOrderEmb (show k ≤ k+m+2*k by omega)
    have hzero : (Matrix.of (projectRows P a ∘ (f.trans u))).det = 0 := hz f
    have hsign := ho t (f.trans u)
    rw [hzero] at hsign
    simp only [signPair, Prod.mk.injEq, decide_eq_decide] at hsign
    exact (ht (le_antisymm (not_lt.mp (fun h ↦ lt_irrefl _ (hsign.2.mp h)))
      (not_lt.mp (fun h ↦ lt_irrefl _ (hsign.1.mp h))))).elim
  · exact ⟨σ, hσ, h, fun i j ↦ hs (i.trans u) (j.trans u)⟩

end Thinning

/-- One Ramsey threshold covers every rank from zero through r. -/
def pooledBound (r m : ℕ) : ℕ :=
  Ramsey.bound (r+m+2*r+(r+2)) (Fintype.card (Palette r)) (r+2)

/-- Extract a sample with positive rapidly separated coordinates and retain
all its signed tests. The number of coordinates can drop all the way to zero. -/
theorem thin_rank {r : ℕ} (m n : ℕ) (hn : pooledBound r m ≤ n) (P : Fin n → Row r) :
    ∃ (e : Fin m ↪o Fin n) (k : ℕ), k ≤ r ∧ ∃ A : Fin m → Row k, Rapid 2 A ∧
      ∀ w : Row r, ∃ c : Row k, ∀ i, (∑ j, P (e i) j * w j) = ∑ j, A i j * c j := by
  obtain ⟨v, hv⟩ := all_ranks (m := r+m+2*r) P hn
  obtain ⟨k, hk, a, hb, ha⟩ := column_basis (P ∘ v)
  let u := Fin.castLEOrderEmb (show k+m+2*k ≤ r+m+2*r by omega)
  obtain ⟨σ, hσ, ho, hs⟩ := ranked hv hk hb u
  let B := projectRows (P ∘ v) a ∘ u
  refine ⟨((middle k).trans u).trans v, k, hk, scaled B σ,
    rapid_scaled hσ ho hs, fun w ↦ ?_⟩
  obtain ⟨c, hc⟩ := ha w
  obtain ⟨d, hd⟩ := span_scaled hσ ho c
  exact ⟨d, fun i ↦ (hc (u (middle k i))).trans (hd i)⟩

end FixedXC
