import CircuitFactors

/-! All products of actual edge factors turn into the proved incidence table. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]

theorem rearrange {m : Row I} (h : Valid m) (w : I → R) :
    (∏ i, if i < m.1 i then w (m.1 i) else 1) =
    (∏ i, if m.1 i < i then w i else 1) := by
  apply Fintype.prod_equiv (Function.Involutive.toPerm m.1 h.1)
  intro i
  change _ = if m.1 (m.1 i) < m.1 i then w (m.1 i) else 1
  rw [h.1 i]

theorem edge_expand {m : Row I} {S : Finset I} (h : Hit m S) (q : I → I → R) :
    raw S q m = ∏ i ∈ S, q i (m.1 i) := by
  unfold raw
  simp only [factorize h]
  rw [prod_mul_distrib,rearrange h.1,←prod_mul_distrib]
  calc
    _ = ∏ i, incoming S q m i := by
      apply prod_congr rfl
      intro i _
      rcases le_or_gt i (m.1 i) with le|lt
      · simp [le,le.not_gt]
      · simp [lt,lt.not_ge]
    _ = _ := by
      unfold incoming
      rw [←prod_filter]
      simp

theorem product_table {m : Row I} (h : Valid m) (S : Finset I) (q : I → I → R) :
    raw S q m = weight m S q := by
  classical
  by_cases he : Hit m S
  · rw [edge_expand he,weight,ite_eq_left he]
  · rw [weight,ite_eq_right he]
    exact by_contradiction (fun ne => he (nonzero_hit h ne))

variable {V : Type*} [AddCommGroup V] {f : Row I → V} {g : V} {p : ℕ}

def TensorTests (f : Row I → V) (p : ℕ)
    (S : Finset I) (q : I → I → ZMod p) :=
  ∃ test : V →+ ZMod p, ∀ m, Valid m → test (f m) = raw S q m

theorem convert_tests {S : Finset I} {q : I → I → ZMod p}
    (h : TensorTests f p S q) : Available f p S q := by
  obtain ⟨test,ht⟩ := h
  exact ⟨test,fun m hm => (ht _ hm).trans (product_table hm S q)⟩

def JointTests (f : Row I → V) (p : ℕ) (g : V) :=
  (∃ trace : V →+ ZMod p, trace g = -1 ∧ ∀ m, Valid m → trace (f m) = 0) ∧
  ∀ S q, Centered S q → TensorTests f p S q

theorem as_marked (h : JointTests f p g) : Marked f p g :=
  ⟨h.1,fun S q hq => convert_tests (h.2 S q hq)⟩

theorem complete [Module.IsTorsionFree ℤ V] {n : ℕ} {b : Coeff I} {r : I}
    {f₀ : Row I → V} (hn : 1 < n)
    (hs₀ : Off f₀ n) (free : ∀ p : ℕ, p.Prime → p ∣ n → ∀ S q, TensorTests f₀ p S q)
    (hs : Off f n) (hc : ∀ p : ℕ, p.Prime → p ∣ n → JointTests f p g)
    (hl : Lift f n g r b)
    (P₀ P : AddSubgroup V)
    (base₀ : ∀ m, Valid m → f₀ m ∈ P₀)
    (base : ∀ m, Valid m → f m ∈ P)
    (cycle : ∃ z ∈ P, Ordinary f (g-z)) :
    (∀ x, Saturation f₀ x → x ∈ P₀ ∧ Ordinary f₀ x) ∧
    (∀ x, Saturation f x → x ∈ P) ∧
    (∀ x, Saturation f x → ∃ z : ℤ, Ordinary f (x-z • g)) ∧
    (∀ z : ℤ, Ordinary f (z • g) ↔ (n : ℤ) ∣ z) ∧ Saturation f g ∧ ¬Ordinary f g :=
  comparison hn hs₀ (fun _ hp hd S q => convert_tests (free _ hp hd S q)) hs
    (fun _ hp hd => as_marked (hc _ hp hd)) hl P₀ P base₀ base cycle

end
end CircuitLabels
