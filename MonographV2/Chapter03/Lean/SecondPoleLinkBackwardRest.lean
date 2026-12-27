import SecondPoleLinkBackwardSolve

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [CommRing R] (g g₀ : Grade R) [Nontrivial R]

theorem backward_rest {Y : R[X]} (w : RowInput R) (T : R[X]) (ht : SectionOK Y w T)
    (hT : g.Good T) (hV : g.Good (vOf Y T))
    (hP : g₀.Good (pOf Y T))
    (h11 : g.pure 3 ((pOf Y T).coeff 11))
    (h7 : g.pure 3 ((pOf Y T).coeff 7))
    (h6 : g.pure 2 (cut (vOf Y T) (pOf Y T) 6))
    (h5 : g.pure 1 (cut (vOf Y T) (pOf Y T) 5))
    (hsrc : LeadingCancel g g₀ Y T) :
    g.pure 0 (Y.coeff 20) ∧ g.pure 2 (Y.coeff 18) ∧ g.pure 1 (Y.coeff 17) := by
  let V := vOf Y T
  let P := pOf Y T
  let B := T*T*V
  let A := V.coeff 6+T.coeff 10
  let D := V.coeff 5+T.coeff 9
  obtain ⟨e20,e18,e17⟩ := backward_last (Y:=Y) ht.cent
  have hB : g.Good B := g.good_mul (g.good_mul hT hT) hV
  have ha := gen_coeff g hT 10
  have hb := gen_coeff g hT 9
  have hA : g.pure 2 A := g.add (gen_coeff g hV 6) ha
  have hD : g.pure 1 D := g.add (gen_coeff g hV 5) hb
  have h9 : g.pure 1 (P.coeff 9) := by
    rw [show P.coeff 9=V.coeff 6*P.coeff 11 by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ht.P9,ht.P11,mul_assoc]]
    exact gen_mul g (gen_coeff g hV 6) h11
  have h10 : g.pure 2 (P.coeff 10) := by rw [show P.coeff 10=0 from ht.P10];exact g.zero _
  have h18 : g.pure 2 (B.coeff 18+T.coeff 7*P.coeff 11+T.coeff 8*P.coeff 10+
      T.coeff 9*P.coeff 9+cut V P 6) :=
    g.add (g.add (g.add (g.add (gen_coeff g hB 18) (gen_mul g (gen_coeff g hT 7) h11))
      (gen_mul g (gen_coeff g hT 8) h10)) (gen_mul g hb h9)) h6
  have h17 : g.pure 1 (B.coeff 17+T.coeff 6*P.coeff 11+T.coeff 7*P.coeff 10+
      T.coeff 8*P.coeff 9+T.coeff 10*P.coeff 7+cut V P 5) :=
    g.add (g.add (g.add (g.add (g.add (gen_coeff g hB 17) (gen_mul g (gen_coeff g hT 6) h11))
      (gen_mul g (gen_coeff g hT 7) h10)) (gen_mul g (gen_coeff g hT 8) h9))
      (gen_mul g ha h7)) h5
  have h8 : g.pure 0 (P.coeff 8) := by
    rcases hsrc with ⟨_,hx,_,hp⟩|⟨_,hy,_,hp⟩
    · exact hp _ (gen_coeff g₀ hP 8) (gen_cancel g hx h18 e18)
    exact hp _ (gen_coeff g₀ hP 8) (gen_cancel g hy h17 e17)
  rw [e20,e18,e17]
  exact ⟨g.add (g.add (g.add (gen_coeff g hB 20) (gen_mul g hb h11)) (gen_mul g ha h10)) h8,
    g.add h18 (gen_mul g hA h8),g.add h17 (gen_mul g hD h8)⟩

#print axioms backward_rest
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
