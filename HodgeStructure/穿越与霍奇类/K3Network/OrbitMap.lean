import OrbitDegree

/-! Polynomial witnesses specialize without a nonvanishing-minor assumption. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {σ I J R K K' : Type} [CommRing K] [CommRing K']
  [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]

omit [Fintype I] [Fintype R] [DecidableEq R] in
theorem map_mm (f : K →+* K') (A : Matrix I J K) (B : Matrix J R K) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  exact f.map_matrix_mul A B i j

omit [Fintype I] in
theorem map_mv (f : K →+* K') (A : Matrix I J K) (x : J → K) :
    f ∘ (A *ᵥ x) = (A.map f) *ᵥ (f ∘ x) := by
  funext i
  exact f.map_mulVec A x i

theorem map_specialize (f : K →+* K') (F : Matrix R J K) (G : Matrix I R K)
    (L : Matrix J I K) (x : I → K) :
    f ∘ probe F G L x =
        probe (F.map f) (G.map f) (L.map f) (f ∘ x) := by
  have ha (M : Matrix R R K) : M.adjugate.map f = (M.map f).adjugate :=
    f.map_adjugate M
  have hd (M : Matrix R R K) : f M.det = (M.map f).det :=
    f.map_det M
  have hs (a : K) (v w : I → K) :
      f ∘ (a • v - w) = f a • (f ∘ v) - f ∘ w := by
    funext i
    simp
  simp only [probe, hs, hd, ha, map_mv, map_mm]

noncomputable def polynomialWitness
    (F : Matrix R J K) (G : Matrix I R K)
    (L : Matrix J I (MvPolynomial σ K)) (x : I → K) :
    I → MvPolynomial σ K :=
  probe (F.map MvPolynomial.C) (G.map MvPolynomial.C) L (MvPolynomial.C ∘ x)

theorem witness_at (a : σ → K) (F : Matrix R J K) (G : Matrix I R K)
    (L : Matrix J I (MvPolynomial σ K)) (x : I → K) :
    eval a ∘ polynomialWitness F G L x = probe F G (L.map (eval a)) x := by
  unfold polynomialWitness
  rw [map_specialize]
  have hf : (F.map (C : K →+* MvPolynomial σ K)).map (eval a) = F := by
    ext
    simp
  have hg : (G.map (C : K →+* MvPolynomial σ K)).map (eval a) = G := by
    ext
    simp
  have hx : eval a ∘ ((C : K →+* MvPolynomial σ K) ∘ x) = x := by
    funext
    simp
  rw [hf,hg,hx]

theorem witness_degree (F : Matrix R J K) (G : Matrix I R K)
    (L : Matrix J I (MvPolynomial σ K)) (x : I → K)
    (hl : ∀ i j, (L i j).totalDegree ≤ 1) (i : I) :
    (polynomialWitness F G L x i).totalDegree ≤ Fintype.card R := by
  apply deg_probe _ _ _ _ _ _ hl _ i <;> simp

end KSOrbit