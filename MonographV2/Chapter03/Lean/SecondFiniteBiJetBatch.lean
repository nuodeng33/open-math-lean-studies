import SecondFiniteBiJetSound

namespace MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
variable {A:Type*} [CommRing A] [Algebra ℚ A]
set_option maxHeartbeats 500000

/-- Discard each annihilated individual product before merging; this keeps
both nilpotent directions independent and avoids the full expansion. -/
def mulBiRatTrim (s t:ℕ):RP→RP→RP
  | [],_=>[]
  | (m,c)::p,q=>mergeRat (trimBiRat s t (mulTermRat m c q)) (mulBiRatTrim s t p q)

theorem evalR_mulBiTrim (n s t:ℕ) (hs:s<n) (ht:t<n) (x:ℕ→A)
    (hxs:(x s)^2=0) (hxt:(x t)^2=0) {d1 d2:ℕ} (hd:d1+d2≤63):
    ∀ p q,expsLeR n d1 p=true→expsLeR n d2 q=true→evalR n x (mulBiRatTrim s t p q)=evalR n x p*evalR n x q
  | [],q,_,_=>by simp [mulBiRatTrim,evalR]
  | (m,c)::p,q,hp,hq=>by
    dsimp only [expsLeR] at hp;rw [Bool.and_eq_true] at hp
    rw [mulBiRatTrim,evalR_merge,evalR_trimBi n s t hs ht x hxs hxt,
      evalR_mulTerm n x hd hp.1 c q hq,evalR_mulBiTrim n s t hs ht x hxs hxt hd p q hp.2 hq,evalR]
    ring

/-- Exactly the four arithmetic edge kinds of the original sparse graph. -/
inductive SecondBiEdge where
  | add (p q r:RP)
  | sub (p q r:RP)
  | mul (p q r:RP)
  | scale (c:ℚ) (p r:RP)

def secondBiEdgeCheck (n s t:ℕ):SecondBiEdge→Bool
  | .add p q r=>decide (mergeRat p q=r)
  | .sub p q r=>decide (mergeRat p (negRat q)=r)
  | .mul p q r=>expsLeR n 10 p && expsLeR n 10 q && decide (mulBiRatTrim s t p q=r)
  | .scale c p r=>decide (scaleRat c p=r)

def secondBiEdgeHolds (n:ℕ) (x:ℕ→A):SecondBiEdge→Prop
  | .add p q r=>evalR n x p+evalR n x q=evalR n x r
  | .sub p q r=>evalR n x p-evalR n x q=evalR n x r
  | .mul p q r=>evalR n x p*evalR n x q=evalR n x r
  | .scale c p r=>algebraMap ℚ A c*evalR n x p=evalR n x r

theorem secondBiEdge_sound (n s t:ℕ) (hs:s<n) (ht:t<n) (x:ℕ→A)
    (hxs:(x s)^2=0) (hxt:(x t)^2=0) (e:SecondBiEdge)
    (h:secondBiEdgeCheck n s t e=true):secondBiEdgeHolds n x e:=by
  cases e with
  | add p q r=>
    simp only [secondBiEdgeCheck,decide_eq_true_eq] at h
    rw [secondBiEdgeHolds,←h,evalR_merge]
  | sub p q r=>
    simp only [secondBiEdgeCheck,decide_eq_true_eq] at h
    rw [secondBiEdgeHolds,←h,evalR_merge,evalR_neg,sub_eq_add_neg]
  | mul p q r=>
    simp only [secondBiEdgeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hq⟩,he⟩:=h
    change evalR n x p*evalR n x q=evalR n x r
    rw [←evalR_mulBiTrim n s t hs ht x hxs hxt (by decide:10+10≤63) p q hp hq,he]
  | scale c p r=>
    simp only [secondBiEdgeCheck,decide_eq_true_eq] at h
    rw [secondBiEdgeHolds,←h,evalR_scale]

theorem secondBiBatch_sound (n s t:ℕ) (hs:s<n) (ht:t<n) (x:ℕ→A)
    (hxs:(x s)^2=0) (hxt:(x t)^2=0) (es:List SecondBiEdge)
    (hall:es.all (secondBiEdgeCheck n s t)=true) (e:SecondBiEdge) (he:e∈es):secondBiEdgeHolds n x e:=
  secondBiEdge_sound n s t hs ht x hxs hxt e (List.all_eq_true.mp hall e he)

#print axioms evalR_mulBiTrim
#print axioms secondBiEdge_sound
#print axioms secondBiBatch_sound
end
end MF25.ReflectionSixthPacket.RatJet
