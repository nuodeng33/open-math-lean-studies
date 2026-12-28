module
public import Ch6Upper.Plane56Ranges
public import Ch6Upper.Plane56Positive
public import Ch6Upper.Plane56NegCertificate

@[expose] public section

/-! The two opposite-slope solutions and exact attainment in Section 6.7. -/
namespace Ch6Upper.Plane56
open JetWords.LowPlane Polynomial MultiplicationBudget Ch6Upper.Dyadic224
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem Neg.inverse_exists : ∃ ψ δ, ChartBranch Neg.point ψ δ :=
  inverse_branch Neg.point (by decide) Neg.rawInverse Neg.errors Neg.vectors
    Neg.errors_eq Neg.all_columns Neg.verified

theorem both_signs :
    ∃ t u t' u' : Block → ℝ, LocalPair t u t' u' := by
  obtain ⟨ψ,_,hψ⟩ := Pos.inverse_exists
  obtain ⟨φ,_,hφ⟩ := Neg.inverse_exists
  obtain ⟨hs,hp⟩ := Pos.realization hψ
  obtain ⟨hr,hn⟩ := Neg.realization hφ
  exact ⟨_,_,_,_,pair_of_charts hs hr hp hn⟩

theorem three_coordinates {p : ℝ[X]} (hp : Centered p) (hr : 0 < lowSize p)
    (hy : ∀ j : ℕ, 6 ≤ j → j ≤ 54 →
        |p.coeff j| ≤ (1/2^100) * (lowSize p/64)^(56-j)) :
    Computes (inputs ℝ) 8 p := by
  obtain ⟨_,_,_,_,pair⟩ := both_signs
  apply pair.cover hp hr
  intro i
  have h := hy (54 - i.val) (by omega) (by omega)
  rw [show 56 - (54 - i.val) = weight i by unfold weight;omega] at h
  exact h

theorem all_five (q : ℝ[X]) (hq : q.natDegree ≤ 5) :
    Computes (inputs ℝ) 8 (X^56 + q) := by
  obtain ⟨_,_,_,_,pair⟩ := both_signs
  exact pair.all_low q hq

theorem bounded_high {M : ℝ} (hm : 0 ≤ M) {p : ℝ[X]} (hp : Centered p)
    (hy : ∀ j : ℕ, 6 ≤ j → j ≤ 54 → |p.coeff j| ≤ M)
    (ext : (64*(1+2^100*M))^52 < |p.coeff 4|) :
    Computes (inputs ℝ) 8 p := by
  obtain ⟨_,_,_,_,pair⟩ := both_signs
  exact pair.uniform_exterior hm hp hy ext

#print axioms Neg.inverse_exists
#print axioms both_signs
#print axioms three_coordinates
#print axioms all_five
#print axioms bounded_high
end
end Ch6Upper.Plane56
