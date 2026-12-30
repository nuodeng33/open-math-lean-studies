import TwinSizes
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.QuotientRing

namespace LocalArity
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  {x y : R}

theorem layers_card (hx : x ≠ 0) (hp : IsRelPrime x y) (k : ℕ) :
    Nat.card (R ⧸ pair (x^(k+1)) y) = Nat.card (R ⧸ pair x y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e := Classical.choice (layer_size hx hp (k+1))
    rw [← Nat.card_congr e,Nat.card_prod,ih,←pow_succ']

theorem mod_card {m q : ℕ} (hm : 1 < m) (hq : 0 < q) :
    Nat.card (ℤ[X] ⧸ pair (axis q) (m:ℤ[X])) = m^q := by
  let I : Ideal ℤ := Ideal.span {(m:ℤ)}
  let T := ℤ ⧸ I
  let f : T[X] := (axis q).map (Ideal.Quotient.mk I)
  let e := Int.quotientSpanNatEquivZMod m
  let _ : Fact (1 < m) := ⟨hm⟩
  let _ : Nontrivial T := e.toEquiv.surjective.nontrivial
  have ht : Nat.card T = m := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod _)
  have hf : f.Monic := by
    apply Monic.map
    simpa [axis] using (monic_X_pow_add_C (1:ℤ) hq.ne')
  have hg : f.natDegree = q := by simp [f,axis,Polynomial.map_add]
  let q1 := AdjoinRoot.Polynomial.quotQuotEquivComm I (axis q)
  let q2 := DoubleQuot.quotQuotEquivQuotSup (I.map (C : ℤ →+* ℤ[X]))
    (Ideal.span {axis q})
  have hb : Nat.card (AdjoinRoot f) = m^q := by
    rw [Nat.card_congr (AdjoinRoot.powerBasis' hf).basis.equivFun.toEquiv,
      Nat.card_fun,ht,Nat.card_eq_fintype_card,Fintype.card_fin,AdjoinRoot.powerBasis'_dim,hg]
  have h1 := Nat.card_congr q1.toEquiv
  have h2 := Nat.card_congr q2.toEquiv
  rw [Ideal.map_span (Ideal.Quotient.mk (I.map (C : ℤ →+* ℤ[X]))),Set.image_singleton] at h2
  have eq := h1.trans h2
  have ha : I.map (C : ℤ →+* ℤ[X]) = Ideal.span {(m:ℤ[X])} := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton]
    simp
  rw [ha,sup_comm] at eq
  exact eq.symm.trans hb

end
end LocalArity
