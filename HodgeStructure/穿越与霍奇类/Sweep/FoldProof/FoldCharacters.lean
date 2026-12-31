import FoldRank

/-! The odd multiplicity calculation yields a rational rank bound
even if character projections have non-rational coefficients. -/
namespace FoldCharacters
variable {O L K : Type*} [CommRing O] [Field L] [CharZero L]
    [Field K] [CharP K 2] {D A B : Type*} [Fintype D] [DecidableEq D]
    [Fintype A] [Fintype B]

omit [CharZero L] [CharP K 2] in
theorem unitLift (ρ : O →+* K) (j : O →+* L) (hj : Function.Injective j)
    (y : Matrix D D O) (h : y.map ρ = 1) :
    (y.map j).rank = Fintype.card D := by
  have h₁ : ρ y.det = 1 := by rw [RingHom.map_det,RingHom.mapMatrix_apply,h,Matrix.det_one]
  have h₂ : y.det ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₁
    exact zero_ne_one h₁
  apply Matrix.rank_of_det_ne_zero
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact fun he => h₂ (hj (he.trans (map_zero j).symm))

omit [CharP K 2] in
theorem charLower (ρ : O →+* K) (j : O →+* L) (hj : Function.Injective j)
    (m : Matrix A B ℤ) (a : Matrix D A O) (b : Matrix B D O)
    (h : (a * m.map (fun x => (x:O)) * b).map ρ = 1)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  have hr := unitLift ρ j hj _ h
  have q : (m.map (fun x => (x:O))).map j = (l*w).map (Rat.castHom L) := by
    rw [←eq]
    ext x y
    simp [Matrix.map_apply]
  rw [Matrix.map_mul,Matrix.map_mul,q,Matrix.map_mul,← Matrix.mul_assoc] at hr
  rw [←hr]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (Fintype.card_fin k).le

structure Packet (K : Type*) [Field K] where
  size : ℕ
  odd : Odd size
  m : Fin size → Fin size → K
  n : Fin size → Fin size → K
  l : Fin size → K
  left : ∀ i j, m i j = m j i
  right : ∀ i j, n i j = n j i
  inverse : ∀ i, ∑ j, m i j * n j i = 1
  root : ∀ i, l i * l i = m i i

omit [Fintype D] in
theorem identity (y : Matrix D D K) (P : D → Packet K)
    (off : ∀ i j, i ≠ j → y i j = 0)
    (onDiag : ∀ i, y i i = FoldOdd.quad (P i).n (P i).l) :
    y = 1 := by
  ext i j
  by_cases e : i=j
  · subst j
    rw [Matrix.one_apply_eq, onDiag]
    exact FoldOdd.oddUnit _ _ _ (P i).left (P i).right (P i).root
      (P i).inverse ((Fintype.card_fin (P i).size).symm ▸ (P i).odd)
  · exact (off i j e).trans (Matrix.one_apply_ne e).symm

/-- Only the matrix entries of the compressed table off the diagonal,
and the characteristic vectors on the diagonal, come from geometry. -/
theorem lower (ρ : O →+* K) (j : O →+* L) (hj : Function.Injective j)
    (m : Matrix A B ℤ) (a : Matrix D A O) (b : Matrix B D O)
    (P : D → Packet K)
    (off : ∀ i j, i ≠ j → ρ ((a * m.map (fun x => (x:O)) * b) i j) = 0)
    (onDiag : ∀ i, ρ ((a * m.map (fun x => (x:O)) * b) i i) =
                    FoldOdd.quad (P i).n (P i).l)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k :=
  charLower ρ j hj m a b (identity _ P off onDiag) l w eq

end FoldCharacters
