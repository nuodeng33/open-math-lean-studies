import OrbitClassify

/-! Degree h squared determines all orbits on an irreducible family with
    constant equation space. Here irreducibility is stated using principal opens. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {σ H S K : Type} [Field K]

def OpensMeet (B : Set (σ → K)) : Prop :=
  ∀ (a : σ → K) (_ : a ∈ B) (b : σ → K) (_ : b ∈ B)
    (p q : MvPolynomial σ K), eval a p ≠ 0 → eval b q ≠ 0 →
      ∃ c ∈ B, eval c p ≠ 0 ∧ eval c q ≠ 0

variable [Fintype H] [DecidableEq H] [Nonempty H] [Fintype S] [DecidableEq S]

theorem local_test (a : S × H × H → K) :
    ∃ p : MvPolynomial (S × H × H) K, eval a p ≠ 0 ∧
      ∀ b, SameEquations (locus a) (locus b) (Fintype.card H ^ 2) →
        eval b p ≠ 0 → represents a b := by
  let x := fun v : H × H => (1 : Matrix H H K) v.1 v.2
  have hx : (pencil a).map (eval a) *ᵥ x = 0 := pencil_identity a
  have hi : (square x).det ≠ 0 := by
    change (1 : Matrix H H K).det ≠ 0
    rw [det_one]
    exact one_ne_zero
  have hn : x ≠ 0 := by
    intro hz
    have hsq : square x = (0 : Matrix H H K) := by
      ext i j
      rw [hz]
      rfl
    exact hi (by rw [hsq,det_zero])
  obtain ⟨r,hr,U,V,F,G,hfact,hF,hG⟩ := factor ((pencil a).map (eval a)) x hx hn
  let w := polynomialWitness F G (pencil a) x
  have hw (i) : (w i).totalDegree ≤ r := by
    simpa [w] using witness_degree F G (pencil a) x (pencil_degree a) i
  have wa : eval a ∘ w = x := by
    rw [show w = polynomialWitness F G (pencil a) x from rfl, witness_at, hfact]
    exact return_point _ _ _ _ _ hF hG (hfact ▸ hx)
  have wk (y) (hy : y ∈ locus a) :
      (pencil a).map (eval y) *ᵥ (eval y ∘ w) = 0 := by
    obtain ⟨P,Q,h⟩ := pencil_move a y hy
    rw [show w = polynomialWitness F G (pencil a) x from rfl, witness_at, h, hfact,
      ← Matrix.mul_assoc P U, Matrix.mul_assoc (P * U) V]
    exact kernel_all _ _ _ _ _
  have hd (b) : eval b (square w).det = (square (eval b ∘ w)).det :=
    (eval b).map_det _
  have h2 : 1 + r ≤ Fintype.card H ^ 2 := by
    rw [Nat.add_comm, ← Nat.succ_eq_add_one]
    simpa [sq] using hr
  refine ⟨(square w).det, by rwa [hd,wa], ?_⟩
  intro b he hd'
  have hv : (pencil a).map (eval b) *ᵥ (eval b ∘ w) = 0 := by
    funext j
    have hj := (deg_vector (pencil a) w (pencil_degree a) hw j).trans h2
    rw [← (eval b).map_mulVec]
    apply (he _ hj).mp _ b (origin b)
    intro y hy
    rw [RingHom.map_mulVec, wk y hy]
    rfl
  refine ⟨square (eval b ∘ w), by rwa [hd] at hd', ?_⟩
  intro s
  have hm := pencil_formula a b (eval b ∘ w) s
  rw [hv] at hm
  exact sub_eq_zero.mp hm.symm

/-- Quadratic-degree relation spaces suffice when the two inputs lie in an
    irreducible family on which those spaces are constant. -/
theorem constant_family (B : Set (S × H × H → K)) (hb : OpensMeet B)
    (he : ∀ a ∈ B, ∀ b ∈ B,
        SameEquations (locus a) (locus b) (Fintype.card H ^ 2)) :
    ∀ a ∈ B, ∀ b ∈ B, represents a b := by
  intro a ha b hbb
  obtain ⟨p,hp,hpa⟩ := local_test a
  obtain ⟨q,hq,hqb⟩ := local_test b
  obtain ⟨c,hc,hpc,hqc⟩ := hb a ha b hbb p q hp hq
  exact compose (hpa c (he a ha c hc) hpc) (reverse (hqb c (he b hbb c hc) hqc))

end KSOrbit