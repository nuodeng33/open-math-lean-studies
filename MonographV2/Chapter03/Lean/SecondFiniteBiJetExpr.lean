import SecondFiniteBiJetBatch

namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxHeartbeats 700000

/-- The actual residual equations only require small expression trees between
monic divisions. This checked evaluator avoids replaying all intermediate
long-division operations or expanding into an untruncated polynomial. -/
inductive SecondBiExpr where
  | lit (p:RP)
  | add (p q:SecondBiExpr)
  | sub (p q:SecondBiExpr)
  | mul (p q:SecondBiExpr)
  | scale (c:ℚ) (p:SecondBiExpr)

def secondBiExprEval (x:ℕ→A):SecondBiExpr→A
  | .lit p=>evalR 45 x p
  | .add p q=>secondBiExprEval x p+secondBiExprEval x q
  | .sub p q=>secondBiExprEval x p-secondBiExprEval x q
  | .mul p q=>secondBiExprEval x p*secondBiExprEval x q
  | .scale c p=>algebraMap ℚ A c*secondBiExprEval x p

def secondBiExprNorm :SecondBiExpr→RP
  | .lit p=>p
  | .add p q=>mergeRat (secondBiExprNorm p) (secondBiExprNorm q)
  | .sub p q=>mergeRat (secondBiExprNorm p) (negRat (secondBiExprNorm q))
  | .mul p q=>mulBiRatTrim 43 44 (secondBiExprNorm p) (secondBiExprNorm q)
  | .scale c p=>scaleRat c (secondBiExprNorm p)

def secondBiExprGood :SecondBiExpr→Bool
  | .lit _=>true
  | .add p q|.sub p q=>secondBiExprGood p && secondBiExprGood q
  | .mul p q=>secondBiExprGood p && secondBiExprGood q &&
      expsLeR 45 10 (secondBiExprNorm p) && expsLeR 45 10 (secondBiExprNorm q)
  | .scale _ p=>secondBiExprGood p

theorem secondBiExpr_sound (x:ℕ→A) (h43:(x 43)^2=0) (h44:(x 44)^2=0):∀ e,
    secondBiExprGood e=true→secondBiExprEval x e=evalR 45 x (secondBiExprNorm e)
  | .lit p,_=>rfl
  | .add p q,h=>by
    simp only [secondBiExprGood,Bool.and_eq_true] at h
    rw [secondBiExprEval,secondBiExprNorm,secondBiExpr_sound x h43 h44 p h.1,
      secondBiExpr_sound x h43 h44 q h.2,evalR_merge]
  | .sub p q,h=>by
    simp only [secondBiExprGood,Bool.and_eq_true] at h
    rw [secondBiExprEval,secondBiExprNorm,secondBiExpr_sound x h43 h44 p h.1,
      secondBiExpr_sound x h43 h44 q h.2,evalR_merge,evalR_neg,sub_eq_add_neg]
  | .mul p q,h=>by
    simp only [secondBiExprGood,Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp,hq⟩,hP⟩,hQ⟩:=h
    rw [secondBiExprEval,secondBiExprNorm,secondBiExpr_sound x h43 h44 p hp,
      secondBiExpr_sound x h43 h44 q hq,
      evalR_mulBiTrim 45 43 44 (by decide) (by decide) x h43 h44 (by decide:10+10≤63) _ _ hP hQ]
  | .scale c p,h=>by
    rw [secondBiExprEval,secondBiExprNorm,secondBiExpr_sound x h43 h44 p h,evalR_scale]

theorem secondBiExpr_checked (x:ℕ→A) (h43:(x 43)^2=0) (h44:(x 44)^2=0)
    (e:SecondBiExpr) (p:RP) (h:secondBiExprGood e=true) (hp:secondBiExprNorm e=p):
    secondBiExprEval x e=evalR 45 x p:=by rw [secondBiExpr_sound x h43 h44 e h,hp]

#print axioms secondBiExpr_sound
#print axioms secondBiExpr_checked
end
end MF25.ReflectionSixthPacket.RatJet
