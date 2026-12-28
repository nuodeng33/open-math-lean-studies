import OrbitCoordinates
import OrbitRuns

/-! Explicit products for the prefixes in both examples. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

private lemma step {n : ℕ} {W : Reg} {p f g : ℝ[X]}
    (h : Program initial n W) (a : f ∈ W) (b : g ∈ W) (c : f*g-p ∈ W) :
    Program initial (n+1) (augment W p) := by
  rw [←augment_eq c]
  exact h.gate a b

private lemma start_le {W : Reg} (h : (1 : ℝ[X]) ∈ W) (hx : X ∈ W) :
    initial ≤ W := augment_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h) hx

theorem buildA : Program initial 6 spaceA := by
  let w2 : Reg := augment initial (X^2)
  have h2 : Program initial 1 w2 := by
    apply step (f := X) (g := X) Program.start initial_X initial_X
    rw [show (X : ℝ[X])*(X) - (X^2) = 0 by ring]
    exact initial.zero_mem
  let w3 : Reg := augment w2 (X^3)
  have h3 : Program initial 2 w3 := by
    apply step (f := X) (g := X^2) h2 (old_mem initial_X) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^2) - (X^3) = 0 by ring]
    exact w2.zero_mem
  let w4 : Reg := augment w3 (H)
  have h4 : Program initial 3 w4 := by
    apply step (f := X^3) (g := X^3-C 2*X) h3 (new_mem _ _) (w3.sub_mem (new_mem _ _) (mul_C_mem 2 (old_mem (old_mem initial_X))))
    rw [show (X : ℝ[X])^3 * (X^3-C 2*X) - H = 0 by unfold H; ring]
    exact w3.zero_mem
  let w5 : Reg := augment w4 (X^8)
  have h5 : Program initial 4 w5 := by
    apply step (f := H+C 4*X^2) (g := X^2) h4 (w4.add_mem (new_mem _ _) (mul_C_mem 4 (old_mem (old_mem (new_mem _ _))))) (old_mem (old_mem (new_mem _ _)))
    rw [show (H+C 4*X^2)*X^2-X^8 = -(C 2*H) by unfold H; rw [show (C (4 : ℝ)) = C 2 ^ 2 by rw [← map_pow]; norm_num]; ring]
    exact w4.neg_mem (mul_C_mem 2 (new_mem _ _))
  let w6 : Reg := augment w5 (X^9)
  have h6 : Program initial 5 w6 := by
    apply step (f := X) (g := X^8) h5 (old_mem (old_mem (old_mem (old_mem initial_X)))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^8) - (X^9) = 0 by ring]
    exact w5.zero_mem
  let w7 : Reg := augment w6 (X^10)
  have h7 : Program initial 6 w7 := by
    apply step (f := X^8) (g := X^2) h6 (old_mem (new_mem _ _)) (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))
    rw [show (X^8 : ℝ[X])*(X^2) - (X^10) = 0 by ring]
    exact w6.zero_mem
  have b0 : (1 : ℝ[X]) ∈ spaceA := basisA_mem 0
  have b1 : (X : ℝ[X]) ∈ spaceA := basisA_mem 1
  have b2 : (X^2 : ℝ[X]) ∈ spaceA := basisA_mem 2
  have b3 : (X^3 : ℝ[X]) ∈ spaceA := basisA_mem 3
  have b4 : (H : ℝ[X]) ∈ spaceA := basisA_mem 4
  have b5 : (X^8 : ℝ[X]) ∈ spaceA := basisA_mem 5
  have b6 : (X^9 : ℝ[X]) ∈ spaceA := basisA_mem 6
  have b7 : (X^10 : ℝ[X]) ∈ spaceA := basisA_mem 7
  have sub : w7 ≤ spaceA := augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (start_le b0 b1) b2) b3) b4) b5) b6) b7
  have rev : spaceA ≤ w7 := by
    apply containsA
    intro i
    fin_cases i
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_one))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))
    · exact (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))
    · exact (old_mem (old_mem (old_mem (new_mem _ _))))
    · exact (old_mem (old_mem (new_mem _ _)))
    · exact (old_mem (new_mem _ _))
    · exact (new_mem _ _)
  rw [←le_antisymm sub rev]
  exact h7

theorem buildB : Program initial 6 spaceB := by
  let w2 : Reg := augment initial (X^2)
  have h2 : Program initial 1 w2 := by
    apply step (f := X) (g := X) Program.start initial_X initial_X
    rw [show (X : ℝ[X])*(X) - (X^2) = 0 by ring]
    exact initial.zero_mem
  let w3 : Reg := augment w2 (X^4)
  have h3 : Program initial 2 w3 := by
    apply step (f := X^2) (g := X^2) h2 (new_mem _ _) (new_mem _ _)
    rw [show (X^2 : ℝ[X])*(X^2) - (X^4) = 0 by ring]
    exact w2.zero_mem
  let w4 : Reg := augment w3 (X^6)
  have h4 : Program initial 3 w4 := by
    apply step (f := X^2) (g := X^4) h3 (old_mem (new_mem _ _)) (new_mem _ _)
    rw [show (X^2 : ℝ[X])*(X^4) - (X^6) = 0 by ring]
    exact w3.zero_mem
  let w5 : Reg := augment w4 (L)
  have h5 : Program initial 4 w5 := by
    apply step (f := X^6) (g := X^2+X) h4 (new_mem _ _) (w4.add_mem (old_mem (old_mem (new_mem _ _))) (old_mem (old_mem (old_mem initial_X))))
    rw [show (X : ℝ[X])^6 * (X^2+X) - L = 0 by unfold L;ring]
    exact w4.zero_mem
  let w6 : Reg := augment w5 (P)
  have h6 : Program initial 5 w6 := by
    apply step (f := X) (g := L) h5 (old_mem (old_mem (old_mem (old_mem initial_X)))) (new_mem _ _)
    rw [show X*L-P=L by unfold P L;ring]
    exact (new_mem _ _)
  let w7 : Reg := augment w6 (Q)
  have h7 : Program initial 6 w7 := by
    apply step (f := X) (g := P) h6 (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))) (new_mem _ _)
    rw [show X*P-Q= -L by unfold P Q L;ring]
    exact w6.neg_mem (old_mem (new_mem _ _))
  have b0 : (1 : ℝ[X]) ∈ spaceB := basisB_mem 0
  have b1 : (X : ℝ[X]) ∈ spaceB := basisB_mem 1
  have b2 : (X^2 : ℝ[X]) ∈ spaceB := basisB_mem 2
  have b3 : (X^4 : ℝ[X]) ∈ spaceB := basisB_mem 3
  have b4 : (X^6 : ℝ[X]) ∈ spaceB := basisB_mem 4
  have b5 : (L : ℝ[X]) ∈ spaceB := basisB_mem 5
  have b6 : (P : ℝ[X]) ∈ spaceB := basisB_mem 6
  have b7 : (Q : ℝ[X]) ∈ spaceB := basisB_mem 7
  have sub : w7 ≤ spaceB := augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (start_le b0 b1) b2) b3) b4) b5) b6) b7
  have rev : spaceB ≤ w7 := by
    apply containsB
    intro i
    fin_cases i
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_one))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))
    · exact (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))
    · exact (old_mem (old_mem (old_mem (new_mem _ _))))
    · exact (old_mem (old_mem (new_mem _ _)))
    · exact (old_mem (new_mem _ _))
    · exact (new_mem _ _)
  rw [←le_antisymm sub rev]
  exact h7

theorem buildS : Program initial 12 spaceS := by
  let w2 : Reg := augment initial (X^2)
  have h2 : Program initial 1 w2 := by
    apply step (f := X) (g := X) Program.start initial_X initial_X
    rw [show (X : ℝ[X])*(X) - (X^2) = 0 by ring]
    exact initial.zero_mem
  let w3 : Reg := augment w2 (X^3)
  have h3 : Program initial 2 w3 := by
    apply step (f := X) (g := X^2) h2 (old_mem initial_X) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^2) - (X^3) = 0 by ring]
    exact w2.zero_mem
  let w4 : Reg := augment w3 (X^4)
  have h4 : Program initial 3 w4 := by
    apply step (f := X) (g := X^3) h3 (old_mem (old_mem initial_X)) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^3) - (X^4) = 0 by ring]
    exact w3.zero_mem
  let w5 : Reg := augment w4 (X^5)
  have h5 : Program initial 4 w5 := by
    apply step (f := X) (g := X^4) h4 (old_mem (old_mem (old_mem initial_X))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^4) - (X^5) = 0 by ring]
    exact w4.zero_mem
  let w6 : Reg := augment w5 (X^7)
  have h6 : Program initial 5 w6 := by
    apply step (f := X^2) (g := X^5) h5 (old_mem (old_mem (old_mem (new_mem _ _)))) (new_mem _ _)
    rw [show (X^2 : ℝ[X])*(X^5) - (X^7) = 0 by ring]
    exact w5.zero_mem
  let w7 : Reg := augment w6 (X^8)
  have h7 : Program initial 6 w7 := by
    apply step (f := X) (g := X^7) h6 (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^7) - (X^8) = 0 by ring]
    exact w6.zero_mem
  let w8 : Reg := augment w7 (X^10)
  have h8 : Program initial 7 w8 := by
    apply step (f := X^2) (g := X^8) h7 (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))) (new_mem _ _)
    rw [show (X^2 : ℝ[X])*(X^8) - (X^10) = 0 by ring]
    exact w7.zero_mem
  let w9 : Reg := augment w8 (X^12)
  have h9 : Program initial 8 w9 := by
    apply step (f := X^2) (g := X^10) h8 (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))) (new_mem _ _)
    rw [show (X^2 : ℝ[X])*(X^10) - (X^12) = 0 by ring]
    exact w8.zero_mem
  let w10 : Reg := augment w9 (X^13)
  have h10 : Program initial 9 w10 := by
    apply step (f := X) (g := X^12) h9 (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X)))))))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^12) - (X^13) = 0 by ring]
    exact w9.zero_mem
  let w11 : Reg := augment w10 (X^14)
  have h11 : Program initial 10 w11 := by
    apply step (f := X) (g := X^13) h10 (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))))))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^13) - (X^14) = 0 by ring]
    exact w10.zero_mem
  let w12 : Reg := augment w11 (X^15)
  have h12 : Program initial 11 w12 := by
    apply step (f := X) (g := X^14) h11 (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X)))))))))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^14) - (X^15) = 0 by ring]
    exact w11.zero_mem
  let w13 : Reg := augment w12 (X^16)
  have h13 : Program initial 12 w13 := by
    apply step (f := X) (g := X^15) h12 (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))))))))) (new_mem _ _)
    rw [show (X : ℝ[X])*(X^15) - (X^16) = 0 by ring]
    exact w12.zero_mem
  have b0 : (1 : ℝ[X]) ∈ spaceS := by simpa [basisS,expS] using basisS_mem 0
  have b1 : (X : ℝ[X]) ∈ spaceS := by simpa [basisS,expS] using basisS_mem 1
  have b2 : (X^2 : ℝ[X]) ∈ spaceS := basisS_mem 2
  have b3 : (X^3 : ℝ[X]) ∈ spaceS := basisS_mem 3
  have b4 : (X^4 : ℝ[X]) ∈ spaceS := basisS_mem 4
  have b5 : (X^5 : ℝ[X]) ∈ spaceS := basisS_mem 5
  have b6 : (X^7 : ℝ[X]) ∈ spaceS := basisS_mem 6
  have b7 : (X^8 : ℝ[X]) ∈ spaceS := basisS_mem 7
  have b8 : (X^10 : ℝ[X]) ∈ spaceS := basisS_mem 8
  have b9 : (X^12 : ℝ[X]) ∈ spaceS := basisS_mem 9
  have b10 : (X^13 : ℝ[X]) ∈ spaceS := basisS_mem 10
  have b11 : (X^14 : ℝ[X]) ∈ spaceS := basisS_mem 11
  have b12 : (X^15 : ℝ[X]) ∈ spaceS := basisS_mem 12
  have b13 : (X^16 : ℝ[X]) ∈ spaceS := basisS_mem 13
  have sub : w13 ≤ spaceS := augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (augment_le (start_le b0 b1) b2) b3) b4) b5) b6) b7) b8) b9) b10) b11) b12) b13
  have rev : spaceS ≤ w13 := by
    apply containsS
    intro i
    fin_cases i
    · norm_num [basisS,expS]
      exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_one))))))))))))
    · norm_num [basisS,expS]
      exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem initial_X))))))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))))
    · exact (old_mem (old_mem (old_mem (old_mem (old_mem (new_mem _ _))))))
    · exact (old_mem (old_mem (old_mem (old_mem (new_mem _ _)))))
    · exact (old_mem (old_mem (old_mem (new_mem _ _))))
    · exact (old_mem (old_mem (new_mem _ _)))
    · exact (old_mem (new_mem _ _))
    · exact (new_mem _ _)
  rw [←le_antisymm sub rev]
  exact h13

#print axioms buildA
#print axioms buildB
#print axioms buildS
end
end MF25.FullOrbit
