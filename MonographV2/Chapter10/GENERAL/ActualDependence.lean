import FlagSmooth
namespace MF01.General
open Set Polynomial
noncomputable section

theorem pairDependent_smul (b:R3) (t:ℝ) : pairDependent (t • b) b := by
  intro i j
  simp [Pi.smul_apply,smul_eq_mul]
  ring

theorem pairDependent_map {f:R3→R3} (hf0:f 0=0) (hfs:∀ t:ℝ,∀ x:R3,f (t•x)=t•f x)
    {a b:R3} (h:pairDependent a b) : pairDependent (f a) (f b) := by
  by_cases hb:b=0
  · subst b
    rw [hf0]
    intro i j
    simp
  · obtain ⟨t,rfl⟩ := proportional_of_dependent h hb
    rw [hfs]
    exact pairDependent_smul _ _

theorem triTarget_smul (g u v t:ℝ) (x:R3) :
    triTarget g u v (t•x)=t•triTarget g u v x := by
  funext i
  fin_cases i <;> simp [triTarget,Pi.smul_apply,smul_eq_mul] <;> ring

theorem triInverse_smul (g u v t:ℝ) (x:R3) :
    triInverse g u v (t•x)=t•triInverse g u v x := by
  funext i
  fin_cases i <;> simp [triInverse,Pi.smul_apply,smul_eq_mul] <;> ring

theorem tri_dependent_iff (g u v:ℝ) (a b:R3) :
    pairDependent (triTarget g u v a) (triTarget g u v b) ↔ pairDependent a b := by
  constructor
  · intro h
    have h0 : triInverse g u v (0:R3)=0 := by funext i; fin_cases i <;> simp [triInverse]
    have H := pairDependent_map h0 (triInverse_smul g u v) h
    rw [triTarget_inv g u v a,triTarget_inv g u v b] at H
    exact H
  · intro h
    have h0 : triTarget g u v (0:R3)=0 := by funext i; fin_cases i <;> simp [triTarget]
    exact pairDependent_map h0 (triTarget_smul g u v) h

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- The actual original exclusion: the three specified coefficients of the
two square reductions have all 2×2 minors zero. -/
def trueDependence (N : P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) : Set (P₀ × R3 × R3) :=
  {w | pairDependent
      (phi (N w.1) k (vector (N w.1 k) (Z1 w.1) (w.2.1 0) (w.2.1 1) (w.2.1 2)))
      (phi (N w.1) k (vector (N w.1 k) (Z2 w.1) (w.2.2 0) (w.2.2 1) (w.2.2 2)))}

omit [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀] in
theorem true_dependence_eq (N:P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p,∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4) :
    trueDependence N Z1 Z2 k = dependenceSet (trueFamily N Z1 k) (trueFamily N Z2 k) := by
  ext w
  rcases w with ⟨p,u,v⟩
  change pairDependent _ _ ↔ pairDependent ((trueFamily N Z1 k).value (p,u)) ((trueFamily N Z2 k).value (p,v))
  rw [trueFamily_value N Z1 k hk hd hm h1 h2, trueFamily_value N Z2 k hk hd hm h1 h2]
  exact (tri_dependent_iff _ _ _ _ _).symm

theorem true_dependence_cover (N:P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p,∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4)
    (hz1:∀ p,(Z1 p).natDegree≤2^k/2) (hz2:∀ p,(Z2 p).natDegree≤2^k/2)
    (hsN:∀ j,CoeffSmooth (fun p=>N p j)) (hs1:CoeffSmooth Z1) (hs2:CoeffSmooth Z2) :
    HasThinCover (Dom4 P₀) (trueDependence N Z1 Z2 k) := by
  rw [true_dependence_eq N Z1 Z2 k hk hd hm h1 h2]
  exact dependence_cover (trueFamily_smooth hsN hs1 k) (trueFamily_smooth hsN hs2 k)
    (trueFamily_highShape N Z1 k hk hd hm h1 h2 hz1)
    (trueFamily_highShape N Z2 k hk hd hm h1 h2 hz2)

theorem true_dependence_dense_path (N:P₀→ℕ→P) (Z1 Z2:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p,∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4)
    (hz1:∀ p,(Z1 p).natDegree≤2^k/2) (hz2:∀ p,(Z2 p).natDegree≤2^k/2)
    (hsN:∀ j,CoeffSmooth (fun p=>N p j)) (hs1:CoeffSmooth Z1) (hs2:CoeffSmooth Z2)
    {U : Set (P₀ × R3 × R3)} (ho:IsOpen U) (hu:U.Nonempty) (hc:Convex ℝ U) :
    U⊆closure (U \ trueDependence N Z1 Z2 k) ∧ IsPathConnected (U \ trueDependence N Z1 Z2 k) := by
  obtain ⟨g,s,hs⟩ := true_dependence_cover N Z1 Z2 k hk hd hm h1 h2 hz1 hz2 hsN hs1 hs2
  exact dense_path_complement hs scalar_pair_dimension ho hu hc

#print axioms true_dependence_cover
#print axioms true_dependence_dense_path
end
end MF01.General
