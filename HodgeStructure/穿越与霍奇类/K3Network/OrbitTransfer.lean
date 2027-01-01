import OrbitMap

/-! Transfer across equal families of low-degree polynomial equations. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {σ J H K : Type}

def SameEquations [CommRing K] (S T : Set (σ → K)) (D : ℕ) : Prop :=
  ∀ p : MvPolynomial σ K, p.totalDegree ≤ D →
    ((∀ x ∈ S, eval x p = 0) ↔ (∀ y ∈ T, eval y p = 0))

def square (v : H × H → K) : Matrix H H K := Matrix.of fun i j => v (i,j)

theorem square_map {R : Type} (f : K → R) (v : H × H → K) :
    (square v).map f = square (f ∘ v) := rfl

variable [Field K] [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype J] [DecidableEq J]

theorem transport (S T : Set (σ → K))
    (he : SameEquations S T (Fintype.card H ^ 3))
    (L : Matrix J (H × H) (MvPolynomial σ K))
    (hl : ∀ j i, (L j i).totalDegree ≤ 1)
    (a : σ → K) (ha : a ∈ S) (x : H × H → K)
    (hx : L.map (eval a) *ᵥ x = 0) (hi : (square x).det ≠ 0)
    (hs : ∀ y ∈ S, ∃ P : Matrix J J K,
      ∃ Q : Matrix (H × H) (H × H) K, L.map (eval y) = P * L.map (eval a) * Q) :
    ∃ b ∈ T, ∃ v : H × H → K, L.map (eval b) *ᵥ v = 0 ∧ (square v).det ≠ 0 := by
  have hn : x ≠ 0 := by
    intro hz
    have hsq : square x = (0 : Matrix H H K) := by
      ext i j
      simp [square, hz]
    exact hi (by rw [hsq, det_zero])
  obtain ⟨r,hr,U,V,F,G,hfact,hF,hG⟩ := factor (L.map (eval a)) x hx hn
  let w := polynomialWitness F G L x
  have hw (i) : (w i).totalDegree ≤ r := by
    simpa [w] using witness_degree F G L x hl i
  have wa : eval a ∘ w = x := by
    rw [show w = polynomialWitness F G L x from rfl, witness_at, hfact]
    exact return_point _ _ _ _ _ hF hG (hfact ▸ hx)
  have wk (y) (hy : y ∈ S) : L.map (eval y) *ᵥ (eval y ∘ w) = 0 := by
    obtain ⟨P,Q,h⟩ := hs y hy
    rw [show w = polynomialWitness F G L x from rfl, witness_at, h, hfact,
      ← Matrix.mul_assoc P U, Matrix.mul_assoc (P * U) V]
    exact kernel_all _ _ _ _ _
  have h2 : r < Fintype.card H ^ 2 := by
    simpa [sq] using hr
  have h3 : 1 + r ≤ Fintype.card H ^ 3 := by
    rw [Nat.add_comm]
    exact Nat.le_trans h2 (Nat.pow_le_pow_right (Fintype.card_pos) (by decide : 2 ≤ 3))
  have hd : (square w).det.totalDegree ≤ Fintype.card H ^ 3 := by
    refine (deg_det _ (d := r) (fun i j => hw (i,j))).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ h2.le
  have hd' (b : σ → K) :
      eval b (square w).det = (square (eval b ∘ w)).det :=
    (eval b).map_det _
  have ex : ∃ b ∈ T, eval b (square w).det ≠ 0 := by
    by_contra! ht
    have hz := (he _ hd).mpr ht a ha
    rw [hd', wa] at hz
    exact hi hz
  obtain ⟨b,hb,hb'⟩ := ex
  refine ⟨b, hb, eval b ∘ w, ?_, by rwa [hd'] at hb'⟩
  funext j
  have hj := (deg_vector L w hl hw j).trans h3
  rw [← (eval b).map_mulVec]
  apply (he _ hj).mp _ b hb
  intro y hy
  rw [RingHom.map_mulVec, wk y hy]
  rfl

end KSOrbit