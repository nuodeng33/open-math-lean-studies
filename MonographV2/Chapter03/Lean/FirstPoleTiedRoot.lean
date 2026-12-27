import FirstPoleTiedHeads
import FirstPoleTiedSource

/-! Choose the actual scaling factors without extracting another root. The two direction vectors need not have the same order. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4300000


open GeometricMass.Peak IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {k : Fin 9} {x : Fin 11 → K}

theorem square_small {a : K} (h : V a<1) : V (a^2)<1 := by
  rw [pow_two,map_mul]
  exact (mul_le_of_le_one_right zero_le h.le).trans_lt h

theorem Physical.project [CharZero K] (p : Physical V k x)
    (hc : CharP (ResidueField V.valuationSubring) 31) : Projected := by
  by_cases m : ∃ j,V (x (oddIdx j))=1
  · exact .intro V hc _ _ _ _ x p.base (p.m_case m)
  have os (j : Fin 3) : V (x (oddIdx j))<1 :=
    lt_of_le_of_ne (p.odd j) (fun t => m ⟨j,t⟩)
  obtain ⟨j,hg,_,bo,oe⟩ := max_group V x oddIdx p.b
  let γ := x (oddIdx j)
  have gs : V (γ^2)<1 := square_small (os j)
  have ox (δ : K) : Axis V (divide γ δ x) oddIdx j := by
    constructor
    · rw [divide_odd]; exact div_self hg
    intro i hi
    rw [divide_odd]
    exact oe i hi
  by_cases n : ∃ i,V (x (midIdx i))=1
  · obtain ⟨i,d⟩ := p.n_case os n
    have b : Chart V true false (γ^2) 1 (divide γ 1 x) :=
      p.patch hg one_ne_zero (mul_one _).symm (one_pow _) gs rfl bo
        (fun i => by rw [div_one]; exact p.mid i)
    exact .intro V hc _ _ _ _ _ b (.n i j (d.mid γ) (ox 1))
  have ms (i : Fin 3) : V (x (midIdx i))<1 :=
    lt_of_le_of_ne (p.mid i) (fun t => n ⟨i,t⟩)
  obtain ⟨i,u⟩ := p.pq_case os ms
  obtain ⟨l,hd,mx,bm,me⟩ := max_group V x midIdx p.a
  let δ := x (midIdx l)
  rcases le_or_gt (V δ) (V (γ^2)) with lo|hi
  · have nd : γ^2≠0 := pow_ne_zero _ hg
    have pos : 0<V (γ^2) := pos_of_ne_zero ((map_ne_zero V).mpr nd)
    have b : Chart V false true 1 ((γ^2)^2) (divide γ (γ^2) x) := by
      refine p.patch hg nd (one_mul _).symm rfl rfl (square_small gs) bo ?_
      intro d
      rw [V.map_div,div_le_one₀ pos]
      exact (mx d).trans lo
    exact .intro V hc _ _ _ _ _ b (.p i j (u.top _ _) (ox _))
  have ds : 0<V δ := pos_of_ne_zero ((map_ne_zero V).mpr hd)
  have eq : γ^2=γ^2/δ*δ := (div_mul_cancel₀ _ hd).symm
  have r : V (γ^2/δ)<1 := by rw [V.map_div,div_lt_one₀ ds];exact hi
  have b : Chart V true true (γ^2/δ) (δ^2) (divide γ δ x) :=
    p.patch hg hd eq rfl r (square_small (ms l)) bo bm
  have de : Axis V (divide γ δ x) midIdx l := by
    constructor
    · rw [divide_mid]; exact div_self hd
    intro a ha
    rw [divide_mid]
    exact me a ha
  exact .intro V hc _ _ _ _ _ b (.q i l j (u.top _ _) de (ox _))

theorem all_directions (point : At31 tiedPoint) : Projected := by
  obtain ⟨W,hc,i,y,p⟩ := auxiliary_normalization point
  exact p.project hc

#print axioms square_small
#print axioms Physical.project
#print axioms all_directions
end
end MultiplicationBudget.BReflection.Balanced
