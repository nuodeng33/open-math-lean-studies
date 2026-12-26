import StagesB.Exchange
import QuarterRankScale
import SecondPoleLinkPlaneRank

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 48000
variable {E : Type} [Field E]
def solveU (a c p r F k : E) : E :=
  ((c*((p*((2:ℕ):E))+((c*(-((2:ℕ):E)))+a)))+((a*((p*(-((1:ℕ):E)))+F))+((r*(-((2:ℕ):E)))+(k*((2:ℕ):E)))))

#print axioms solveU

theorem solveU_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k a₀ c₀ p₀ r₀ F₀ k₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) :
    R (solveU a c p r F k) (solveU a₀ c₀ p₀ r₀ F₀ k₀) :=
  (g.add (g.mul hc (g.add (g.mul hp (g.nat 2)) (g.add (g.mul hc (g.neg (g.nat 2))) ha))) (g.add (g.mul ha (g.add (g.mul hp (g.neg (g.nat 1))) hF)) (g.add (g.mul hr (g.neg (g.nat 2))) (g.mul hk (g.nat 2)))))

theorem solveU_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) : solveU a c p r F k ∈ K :=
  solveU_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) ha hc hp hr hF hk

#print axioms solveU_rel
#print axioms solveU_mem

def solveV (a c p r F k t G : E) : E :=
  ((a*((p*((c*((3:ℕ):E))+((a*(-((3:ℕ):E)))+F)))+((c*((c*(-((3:ℕ):E)))+(a*((3:ℕ):E))))+((r*(-((4:ℕ):E)))+((k*((4:ℕ):E))+((a*(F*((3:ℕ):E)))+G))))))+((k*((p*((2:ℕ):E))+(c*(-((2:ℕ):E)))))+(t*(-((2:ℕ):E)))))

#print axioms solveV

theorem solveV_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k t G a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) (ht : R t t₀) (hG : R G G₀) :
    R (solveV a c p r F k t G) (solveV a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hc (g.nat 3)) (g.add (g.mul ha (g.neg (g.nat 3))) hF))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 3))) (g.mul ha (g.nat 3)))) (g.add (g.mul hr (g.neg (g.nat 4))) (g.add (g.mul hk (g.nat 4)) (g.add (g.mul ha (g.mul hF (g.nat 3))) hG)))))) (g.add (g.mul hk (g.add (g.mul hp (g.nat 2)) (g.mul hc (g.neg (g.nat 2))))) (g.mul ht (g.neg (g.nat 2)))))

theorem solveV_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k t G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) (ht : t ∈ K) (hG : G ∈ K) : solveV a c p r F k t G ∈ K :=
  solveV_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) (t₀ := t) (G₀ := G) ha hc hp hr hF hk ht hG

#print axioms solveV_rel
#print axioms solveV_mem

def solveB (a c p r F k t G : E) : E :=
  ((a*((c*((p*((p*(-((1:ℕ):E)))+((c*(-((4:ℕ):E)))+((a*((6:ℕ):E))+F))))+((c*((c*((3:ℕ):E))+((a*(-((3:ℕ):E)))+F)))+((F*((a*(-((6:ℕ):E)))+(F*(-((1:ℕ):E)))))+((r*((7:ℕ):E))+((k*(-((7:ℕ):E)))+(G*(-((1:ℕ):E)))))))))+((p*((p*((p*((2:ℕ):E))+((a*(-((3:ℕ):E)))+(F*(-((2:ℕ):E))))))+((r*(-((7:ℕ):E)))+((k*((7:ℕ):E))+((a*(F*((6:ℕ):E)))+G)))))+((F*((r*((6:ℕ):E))+((k*(-((7:ℕ):E)))+((a*(F*(-((3:ℕ):E))))+(G*(-((1:ℕ):E)))))))+t))))+((c*((p*((p*((p*(-((2:ℕ):E)))+((c*((4:ℕ):E))+(F*((2:ℕ):E)))))+((c*((c*(-((2:ℕ):E)))+(F*(-((4:ℕ):E)))))+(k*(-((4:ℕ):E))))))+((c*((r*(-((2:ℕ):E)))+((k*((4:ℕ):E))+(c*(F*((2:ℕ):E))))))+((t*((2:ℕ):E))+(r*(F*((2:ℕ):E)))))))+((r*((p*((p*((2:ℕ):E))+(F*(-((2:ℕ):E)))))+((r*(-((2:ℕ):E)))+(k*((4:ℕ):E)))))+((t*((p*(-((2:ℕ):E)))+(F*((2:ℕ):E))))+(k*(k*(-((2:ℕ):E))))))))

#print axioms solveB

theorem solveB_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k t G a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) (ht : R t t₀) (hG : R G G₀) :
    R (solveB a c p r F k t G) (solveB a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 1))) (g.add (g.mul hc (g.neg (g.nat 4))) (g.add (g.mul ha (g.nat 6)) hF)))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 3)) (g.add (g.mul ha (g.neg (g.nat 3))) hF))) (g.add (g.mul hF (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.neg (g.nat 1))))) (g.add (g.mul hr (g.nat 7)) (g.add (g.mul hk (g.neg (g.nat 7))) (g.mul hG (g.neg (g.nat 1))))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 2)))))) (g.add (g.mul hr (g.neg (g.nat 7))) (g.add (g.mul hk (g.nat 7)) (g.add (g.mul ha (g.mul hF (g.nat 6))) hG))))) (g.add (g.mul hF (g.add (g.mul hr (g.nat 6)) (g.add (g.mul hk (g.neg (g.nat 7))) (g.add (g.mul ha (g.mul hF (g.neg (g.nat 3)))) (g.mul hG (g.neg (g.nat 1))))))) ht)))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.add (g.mul hc (g.nat 4)) (g.mul hF (g.nat 2))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 2))) (g.mul hF (g.neg (g.nat 4))))) (g.mul hk (g.neg (g.nat 4)))))) (g.add (g.mul hc (g.add (g.mul hr (g.neg (g.nat 2))) (g.add (g.mul hk (g.nat 4)) (g.mul hc (g.mul hF (g.nat 2)))))) (g.add (g.mul ht (g.nat 2)) (g.mul hr (g.mul hF (g.nat 2))))))) (g.add (g.mul hr (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.mul hF (g.neg (g.nat 2))))) (g.add (g.mul hr (g.neg (g.nat 2))) (g.mul hk (g.nat 4))))) (g.add (g.mul ht (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hF (g.nat 2)))) (g.mul hk (g.mul hk (g.neg (g.nat 2))))))))

theorem solveB_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k t G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) (ht : t ∈ K) (hG : G ∈ K) : solveB a c p r F k t G ∈ K :=
  solveB_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) (t₀ := t) (G₀ := G) ha hc hp hr hF hk ht hG

#print axioms solveB_rel
#print axioms solveB_mem

def solveD (a c p r F k t G : E) : E :=
  ((a*((F*((p*((p*((p*(-((2:ℕ):E)))+(c+((a*((3:ℕ):E))+(F*((2:ℕ):E))))))+((c*(c+((a*(-((3:ℕ):E)))+(F*(-((2:ℕ):E))))))+((r*((5:ℕ):E))+((k*(-((7:ℕ):E)))+((a*(F*(-((6:ℕ):E))))+(G*(-((1:ℕ):E)))))))))+((F*((c*((c*(-((1:ℕ):E)))+((a*((3:ℕ):E))+F)))+((r*(-((5:ℕ):E)))+((k*((6:ℕ):E))+((a*(F*((3:ℕ):E)))+G)))))+((r*(c+(a*((3:ℕ):E))))+(t+(k*(a*(-((3:ℕ):E)))))))))+((r*((p*((p*((2:ℕ):E))+((c*(-((1:ℕ):E)))+(a*(-((3:ℕ):E))))))+((c*((c*(-((1:ℕ):E)))+(a*((3:ℕ):E))))+((r*(-((5:ℕ):E)))+((k*((10:ℕ):E))+G)))))+((k*((c*((p*(-((3:ℕ):E)))+((c*((3:ℕ):E))+(a*(-((3:ℕ):E))))))+((p*(a*((3:ℕ):E)))+((k*(-((5:ℕ):E)))+(G*(-((1:ℕ):E)))))))+(t*((p*(-((2:ℕ):E)))+(c*((3:ℕ):E))))))))+((c*((p*((F*((p*((p*((2:ℕ):E))+((c*(-((4:ℕ):E)))+(F*(-((2:ℕ):E))))))+((c*((c*((2:ℕ):E))+(F*((4:ℕ):E))))+(r*((2:ℕ):E)))))+((r*((p*(-((2:ℕ):E)))+(c*((4:ℕ):E))))+(t*((2:ℕ):E)))))+((r*((r*(-((2:ℕ):E)))+((c*(c*(-((2:ℕ):E))))+(F*(F*(-((2:ℕ):E)))))))+((c*((t*(-((2:ℕ):E)))+(c*(F*(F*(-((2:ℕ):E)))))))+(k*(k*((2:ℕ):E)))))))+((p*((r*((F*((p*(-((2:ℕ):E)))+(F*((2:ℕ):E))))+(r*((2:ℕ):E))))+((t*(F*((2:ℕ):E)))+(k*(k*(-((2:ℕ):E)))))))+(t*((r*(-((4:ℕ):E)))+((k*((4:ℕ):E))+(F*(F*(-((2:ℕ):E))))))))))

#print axioms solveD

theorem solveD_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k t G a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) (ht : R t t₀) (hG : R G G₀) :
    R (solveD a c p r F k t G) (solveD a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hF (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.add hc (g.add (g.mul ha (g.nat 3)) (g.mul hF (g.nat 2)))))) (g.add (g.mul hc (g.add hc (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 2)))))) (g.add (g.mul hr (g.nat 5)) (g.add (g.mul hk (g.neg (g.nat 7))) (g.add (g.mul ha (g.mul hF (g.neg (g.nat 6)))) (g.mul hG (g.neg (g.nat 1))))))))) (g.add (g.mul hF (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 1))) (g.add (g.mul ha (g.nat 3)) hF))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.add (g.mul hk (g.nat 6)) (g.add (g.mul ha (g.mul hF (g.nat 3))) hG))))) (g.add (g.mul hr (g.add hc (g.mul ha (g.nat 3)))) (g.add ht (g.mul hk (g.mul ha (g.neg (g.nat 3))))))))) (g.add (g.mul hr (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.add (g.mul hc (g.neg (g.nat 1))) (g.mul ha (g.neg (g.nat 3)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 1))) (g.mul ha (g.nat 3)))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.add (g.mul hk (g.nat 10)) hG))))) (g.add (g.mul hk (g.add (g.mul hc (g.add (g.mul hp (g.neg (g.nat 3))) (g.add (g.mul hc (g.nat 3)) (g.mul ha (g.neg (g.nat 3)))))) (g.add (g.mul hp (g.mul ha (g.nat 3))) (g.add (g.mul hk (g.neg (g.nat 5))) (g.mul hG (g.neg (g.nat 1))))))) (g.mul ht (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hc (g.nat 3)))))))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hF (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.add (g.mul hc (g.neg (g.nat 4))) (g.mul hF (g.neg (g.nat 2)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 2)) (g.mul hF (g.nat 4)))) (g.mul hr (g.nat 2))))) (g.add (g.mul hr (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hc (g.nat 4)))) (g.mul ht (g.nat 2))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 2))) (g.add (g.mul hc (g.mul hc (g.neg (g.nat 2)))) (g.mul hF (g.mul hF (g.neg (g.nat 2))))))) (g.add (g.mul hc (g.add (g.mul ht (g.neg (g.nat 2))) (g.mul hc (g.mul hF (g.mul hF (g.neg (g.nat 2))))))) (g.mul hk (g.mul hk (g.nat 2))))))) (g.add (g.mul hp (g.add (g.mul hr (g.add (g.mul hF (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hF (g.nat 2)))) (g.mul hr (g.nat 2)))) (g.add (g.mul ht (g.mul hF (g.nat 2))) (g.mul hk (g.mul hk (g.neg (g.nat 2))))))) (g.mul ht (g.add (g.mul hr (g.neg (g.nat 4))) (g.add (g.mul hk (g.nat 4)) (g.mul hF (g.mul hF (g.neg (g.nat 2))))))))))

theorem solveD_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k t G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) (ht : t ∈ K) (hG : G ∈ K) : solveD a c p r F k t G ∈ K :=
  solveD_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) (t₀ := t) (G₀ := G) ha hc hp hr hF hk ht hG

#print axioms solveD_rel
#print axioms solveD_mem

def solveG (a c p r F k t G : E) : E :=
  ((a*((F*((r*((c*((p*(-((1:ℕ):E)))+((c*(-((1:ℕ):E)))+((a*((3:ℕ):E))+F))))+((p*((p*((2:ℕ):E))+(a*(-((3:ℕ):E)))))+((r*(-((5:ℕ):E)))+((k*((6:ℕ):E))+((a*(F*((3:ℕ):E)))+(G*((6:ℕ):E))))))))+((G*((c*((p*((2:ℕ):E))+(c+((a*(-((3:ℕ):E)))+(F*(-((1:ℕ):E)))))))+((p*((p*(-((2:ℕ):E)))+(a*((6:ℕ):E))))+((k*(-((6:ℕ):E)))+((a*(F*(-((3:ℕ):E))))+(G*(-((1:ℕ):E))))))))+(t*((c*(-((1:ℕ):E)))+(a*(-((3:ℕ):E))))))))+((p*((G*((p*((p*((2:ℕ):E))+((c*(-((1:ℕ):E)))+(a*(-((3:ℕ):E))))))+((c*((c*(-((1:ℕ):E)))+(a*((3:ℕ):E))))+((r*(-((5:ℕ):E)))+((k*((6:ℕ):E))+G)))))+(t*((p*(-((2:ℕ):E)))+(c+(a*((3:ℕ):E)))))))+(t*((c*(c+(a*(-((3:ℕ):E)))))+((r*((5:ℕ):E))+((k*(-((6:ℕ):E)))+(G*(-((1:ℕ):E))))))))))+((c*((p*((G*((p*((p*(-((2:ℕ):E)))+((c*((4:ℕ):E))+(F*((2:ℕ):E)))))+((c*((c*(-((2:ℕ):E)))+(F*(-((4:ℕ):E)))))+(r*(-((2:ℕ):E))))))+((t*((p*((2:ℕ):E))+(c*(-((4:ℕ):E)))))+(r*(F*((p*(-((2:ℕ):E)))+(c*((4:ℕ):E))))))))+((r*((F*((r*(-((2:ℕ):E)))+((c*(c*(-((2:ℕ):E))))+(G*((2:ℕ):E)))))+(t*((2:ℕ):E))))+(c*(c*((t*((2:ℕ):E))+(G*(F*((2:ℕ):E)))))))))+((t*((r*((p*(-((2:ℕ):E)))+(F*(-((2:ℕ):E)))))+((G*((p*(-((2:ℕ):E)))+(F*((2:ℕ):E))))+(t*((2:ℕ):E)))))+(r*(p*((G*((p*((2:ℕ):E))+(F*(-((2:ℕ):E)))))+(r*(F*((2:ℕ):E)))))))))

#print axioms solveG

theorem solveG_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k t G a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) (ht : R t t₀) (hG : R G G₀) :
    R (solveG a c p r F k t G) (solveG a₀ c₀ p₀ r₀ F₀ k₀ t₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hF (g.add (g.mul hr (g.add (g.mul hc (g.add (g.mul hp (g.neg (g.nat 1))) (g.add (g.mul hc (g.neg (g.nat 1))) (g.add (g.mul ha (g.nat 3)) hF)))) (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.mul ha (g.neg (g.nat 3))))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.add (g.mul hk (g.nat 6)) (g.add (g.mul ha (g.mul hF (g.nat 3))) (g.mul hG (g.nat 6)))))))) (g.add (g.mul hG (g.add (g.mul hc (g.add (g.mul hp (g.nat 2)) (g.add hc (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 1))))))) (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul ha (g.nat 6)))) (g.add (g.mul hk (g.neg (g.nat 6))) (g.add (g.mul ha (g.mul hF (g.neg (g.nat 3)))) (g.mul hG (g.neg (g.nat 1)))))))) (g.mul ht (g.add (g.mul hc (g.neg (g.nat 1))) (g.mul ha (g.neg (g.nat 3)))))))) (g.add (g.mul hp (g.add (g.mul hG (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.add (g.mul hc (g.neg (g.nat 1))) (g.mul ha (g.neg (g.nat 3)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 1))) (g.mul ha (g.nat 3)))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.add (g.mul hk (g.nat 6)) hG))))) (g.mul ht (g.add (g.mul hp (g.neg (g.nat 2))) (g.add hc (g.mul ha (g.nat 3))))))) (g.mul ht (g.add (g.mul hc (g.add hc (g.mul ha (g.neg (g.nat 3))))) (g.add (g.mul hr (g.nat 5)) (g.add (g.mul hk (g.neg (g.nat 6))) (g.mul hG (g.neg (g.nat 1)))))))))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hG (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.add (g.mul hc (g.nat 4)) (g.mul hF (g.nat 2))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 2))) (g.mul hF (g.neg (g.nat 4))))) (g.mul hr (g.neg (g.nat 2)))))) (g.add (g.mul ht (g.add (g.mul hp (g.nat 2)) (g.mul hc (g.neg (g.nat 4))))) (g.mul hr (g.mul hF (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hc (g.nat 4)))))))) (g.add (g.mul hr (g.add (g.mul hF (g.add (g.mul hr (g.neg (g.nat 2))) (g.add (g.mul hc (g.mul hc (g.neg (g.nat 2)))) (g.mul hG (g.nat 2))))) (g.mul ht (g.nat 2)))) (g.mul hc (g.mul hc (g.add (g.mul ht (g.nat 2)) (g.mul hG (g.mul hF (g.nat 2))))))))) (g.add (g.mul ht (g.add (g.mul hr (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hF (g.neg (g.nat 2))))) (g.add (g.mul hG (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hF (g.nat 2)))) (g.mul ht (g.nat 2))))) (g.mul hr (g.mul hp (g.add (g.mul hG (g.add (g.mul hp (g.nat 2)) (g.mul hF (g.neg (g.nat 2))))) (g.mul hr (g.mul hF (g.nat 2)))))))))

theorem solveG_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k t G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) (ht : t ∈ K) (hG : G ∈ K) : solveG a c p r F k t G ∈ K :=
  solveG_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) (t₀ := t) (G₀ := G) ha hc hp hr hF hk ht hG

#print axioms solveG_rel
#print axioms solveG_mem

variable [CharZero E]
def axisX4 (z : Source E) (F : E) : E :=
  (((z 1)*(((z 4)*((2:ℕ):E))+(((z 1)*(-((2:ℕ):E)))+(z 5))))+(((z 5)*(((z 4)*(-((1:ℕ):E)))+F))+(((z 7)*(-((1:ℕ):E)))+(((z 3)*(-((2:ℕ):E)))+((z 0)*((2:ℕ):E))))))

def axisY4 (z : Source E) (G : E) : E :=
  (((z 5)*(((z 4)*((z 4)+((z 1)*(-((4:ℕ):E)))))+(((z 7)*((3:ℕ):E))+(((z 3)*((2:ℕ):E))+(((z 0)*(-((2:ℕ):E)))+(((z 1)*((z 1)*((3:ℕ):E)))+G))))))+(((z 4)*(((z 1)*(((z 4)*(-((2:ℕ):E)))+((z 1)*((2:ℕ):E))))+((z 7)+((z 3)*((2:ℕ):E)))))+(((z 6)*(-((1:ℕ):E)))+(((z 2)*(-((2:ℕ):E)))+((z 0)*((z 1)*(-((2:ℕ):E))))))))


theorem mono4 (z : Source E) (hz : ZeroRows z) (F G : E) (hf : z 25=F*z 24+G*z 23) :
    z 24*axisX4 z F+z 23*axisY4 z G=0 := by
  have h : mRow z 4=0 := hz.1 (4:Fin 8)
  rw [mRow,head_eq21 z hz,head_eq22 z hz,head_eq26 z hz] at h
  unfold head21 head22 head26 at h
  rw [hf] at h
  unfold axisX4 axisY4
  linear_combination h

#print axioms mono4
def axisX2 (z : Source E) (F : E) : E :=
  (((z 4)*(((z 1)*(((z 4)*(((z 4)*(-((2:ℕ):E)))+(((z 1)*((2:ℕ):E))+(z 5))))+(((z 5)*(((z 1)*(-((1:ℕ):E)))+(F*(-((2:ℕ):E)))))+(((z 7)*(-((1:ℕ):E)))+((z 3)*((2:ℕ):E))))))+(((z 4)*(((z 7)*((2:ℕ):E))+(((z 3)*((2:ℕ):E))+((z 0)*(-((2:ℕ):E))))))+(((z 5)*((z 3)+((z 0)*(-((2:ℕ):E)))))+(((z 6)*(-((1:ℕ):E)))+((z 7)*(F*(-((1:ℕ):E)))))))))+(((z 1)*(((z 5)*(((z 3)*(-((1:ℕ):E)))+(((z 0)*((2:ℕ):E))+((z 1)*F))))+((z 6)+(((z 7)*F)+((z 3)*((z 1)*(-((2:ℕ):E))))))))+(((z 3)*(((z 7)*(-((2:ℕ):E)))+(((z 3)*(-((2:ℕ):E)))+((z 0)*((2:ℕ):E)))))+(((z 0)*((z 7)+((z 5)*(F*((2:ℕ):E)))))+(((z 6)*F)+(((z 2)*((z 5)*(-((1:ℕ):E))))+(z 9)))))))

def axisY2 (z : Source E) (G : E) : E :=
  (((z 4)*(((z 4)*(((z 1)*(((z 4)*(((z 4)*((2:ℕ):E))+(((z 1)*(-((2:ℕ):E)))+((z 5)*((2:ℕ):E)))))+((z 7)+(((z 3)*(-((2:ℕ):E)))+(((z 0)*((2:ℕ):E))+((z 1)*((z 5)*(-((2:ℕ):E)))))))))+(((z 5)*(((z 7)*(-((3:ℕ):E)))+(((z 3)*(-((4:ℕ):E)))+((z 0)*((4:ℕ):E)))))+(((z 4)*(((z 7)*(-((2:ℕ):E)))+((z 3)*(-((2:ℕ):E)))))+(((z 6)*((2:ℕ):E))+((z 2)*((2:ℕ):E)))))))+(((z 1)*(((z 5)*(((z 0)*(-((2:ℕ):E)))+(G*(-((2:ℕ):E)))))+(((z 6)*(-((1:ℕ):E)))+((z 3)*((z 1)*((2:ℕ):E))))))+(((z 7)*(((z 3)*((3:ℕ):E))+(((z 0)*(-((1:ℕ):E)))+(G*(-((1:ℕ):E))))))+(((z 2)*((z 5)*((2:ℕ):E)))+(((z 3)*((z 3)*((2:ℕ):E)))+((z 9)*(-((1:ℕ):E)))))))))+(((z 3)*(((z 5)*(((z 7)*((3:ℕ):E))+(((z 3)*((3:ℕ):E))+(((z 0)*(-((4:ℕ):E)))+((z 1)*((z 1)*((2:ℕ):E)))))))+(((z 1)*(((z 7)*(-((1:ℕ):E)))+((z 0)*(-((2:ℕ):E)))))+(((z 6)*(-((2:ℕ):E)))+((z 2)*(-((2:ℕ):E)))))))+(((z 5)*(((z 0)*((z 0)+(G*((2:ℕ):E))))+((z 1)*(((z 2)*(-((2:ℕ):E)))+((z 1)*G)))))+(((z 6)*((z 0)+G))+(((z 7)*(((z 2)*(-((1:ℕ):E)))+((z 1)*G)))+(z 8))))))


theorem mono2 (z : Source E) (hz : ZeroRows z) (F G : E) (hf : z 25=F*z 24+G*z 23) :
    z 24*axisX2 z F+z 23*axisY2 z G=0 := by
  have h : mRow z 2=0 := hz.1 (2:Fin 8)
  rw [mRow,head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,head_eq27 z hz] at h
  unfold head21 head22 head26 head27 at h
  rw [hf] at h
  unfold axisX2 axisY2
  linear_combination h

#print axioms mono2
def axisX1 (z : Source E) (F : E) : E :=
  (((z 3)*(((z 4)*(((z 1)*(((z 4)*(-((2:ℕ):E)))+(((z 1)*((2:ℕ):E))+(z 5))))+(((z 7)*((2:ℕ):E))+(((z 3)*((2:ℕ):E))+((z 0)*(-((2:ℕ):E)))))))+(((z 5)*(((z 1)*(((z 1)*(-((1:ℕ):E)))+(F*(-((2:ℕ):E)))))+((z 3)+((z 0)*(-((2:ℕ):E))))))+(((z 7)*(((z 1)*(-((1:ℕ):E)))+(F*(-((1:ℕ):E)))))+(((z 6)*(-((1:ℕ):E)))+((z 2)*(-((2:ℕ):E))))))))+(((z 2)*(((z 1)*(((z 4)*((2:ℕ):E))+(((z 1)*(-((2:ℕ):E)))+((z 5)*(-((1:ℕ):E))))))+(((z 7)*(-((2:ℕ):E)))+((z 0)*((2:ℕ):E)))))+(((z 0)*(((z 5)*((z 0)+((z 1)*(F*((2:ℕ):E)))))+((z 6)+((z 7)*F))))+((F*(((z 6)*(z 1))+(z 9)))+(z 8)))))

def axisY1 (z : Source E) (G : E) : E :=
  (((z 3)*(((z 4)*(((z 1)*(((z 4)*(((z 4)*((2:ℕ):E))+(((z 1)*(-((2:ℕ):E)))+((z 5)*((2:ℕ):E)))))+((z 7)+(((z 0)*((2:ℕ):E))+((z 1)*((z 5)*(-((2:ℕ):E))))))))+(((z 5)*(((z 7)*(-((3:ℕ):E)))+(((z 3)*(-((4:ℕ):E)))+((z 0)*((4:ℕ):E)))))+(((z 4)*(((z 7)*(-((2:ℕ):E)))+((z 3)*(-((2:ℕ):E)))))+(((z 6)*((2:ℕ):E))+((z 2)*((4:ℕ):E)))))))+(((z 1)*(((z 5)*(((z 3)*((2:ℕ):E))+(((z 0)*(-((2:ℕ):E)))+(G*(-((2:ℕ):E))))))+((z 6)*(-((1:ℕ):E)))))+(((z 7)*((z 3)+(((z 0)*(-((1:ℕ):E)))+(G*(-((1:ℕ):E))))))+(((z 2)*((z 5)*((4:ℕ):E)))+((z 9)*(-((1:ℕ):E))))))))+(((z 2)*(((z 1)*(((z 4)*(((z 4)*(-((2:ℕ):E)))+(((z 1)*((2:ℕ):E))+((z 5)*(-((2:ℕ):E))))))+(((z 7)*(-((1:ℕ):E)))+(((z 0)*(-((2:ℕ):E)))+((z 1)*((z 5)*((2:ℕ):E)))))))+(((z 7)*(((z 4)*((2:ℕ):E))+((z 5)*((3:ℕ):E))))+(((z 6)*(-((2:ℕ):E)))+(((z 2)*(-((2:ℕ):E)))+((z 0)*((z 5)*(-((4:ℕ):E)))))))))+((G*(((z 0)*((z 7)+((z 1)*((z 5)*((2:ℕ):E)))))+(((z 6)*(z 1))+(z 9))))+((z 10)*(-((2:ℕ):E))))))


theorem mono1 (z : Source E) (hz : ZeroRows z) (F G : E) (hf : z 25=F*z 24+G*z 23) :
    z 24*axisX1 z F+z 23*axisY1 z G=0 := by
  have h : mRow z 1=0 := hz.1 (1:Fin 8)
  rw [mRow,head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,head_eq27 z hz] at h
  unfold head21 head22 head26 head27 at h
  rw [hf] at h
  unfold axisX1 axisY1
  linear_combination h

#print axioms mono1

omit [CharZero E] in
theorem separate (m n i l u v : E) (hd : l*m ≠ i*n)
    (h : n*u+m*v=0) (h' : l*u+i*v=0) : u=0 ∧ v=0 := by
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination m*h'-i*h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  linear_combination l*h-n*h'

def solved (z : Source E) (F G : E) : Prop :=
  (z 7) = solveU (z 5) (z 1) (z 4) (z 3) F (z 0) ∧
  (z 6) = solveV (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G ∧
  (z 9) = solveB (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G ∧
  (z 8) = solveD (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G ∧
  (z 10) = solveG (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G/2

theorem solve_axes (z : Source E) (hz : ZeroRows z) (hw : ZeroRows (StagesB.exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hd : z 16*z 23 ≠ z 15*z 24) :
    solved z F G ∧ (G = -(F^2) ∨ z 2=planeT (z 5) (z 1) (z 4) (z 3) F (z 0) G/2) := by
  obtain ⟨hX4,hY4⟩ := separate (z 23) (z 24) (z 15) (z 16) (axisX4 z F) (axisY4 z G)
    hd (mono4 z hz F G hf) (mono4 _ hw F G ho)
  unfold axisX4 at hX4
  unfold axisY4 at hY4
  obtain ⟨hX2,hY2⟩ := separate (z 23) (z 24) (z 15) (z 16) (axisX2 z F) (axisY2 z G)
    hd (mono2 z hz F G hf) (mono2 _ hw F G ho)
  unfold axisX2 at hX2
  unfold axisY2 at hY2
  obtain ⟨hX1,hY1⟩ := separate (z 23) (z 24) (z 15) (z 16) (axisX1 z F) (axisY1 z G)
    hd (mono1 z hz F G hf) (mono1 _ hw F G ho)
  unfold axisX1 at hX1
  unfold axisY1 at hY1
  have hu : (z 7) = solveU (z 5) (z 1) (z 4) (z 3) F (z 0) := by
    unfold solveU
    linear_combination -hX4
  have hv : (z 6) = solveV (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G := by
    rw [hu] at hY4
    unfold solveU at hY4
    unfold solveV
    linear_combination -hY4
  have hb : (z 9) = solveB (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G := by
    rw [hu,hv] at hX2
    unfold solveU solveV at hX2
    unfold solveB
    linear_combination hX2
  have hd : (z 8) = solveD (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G := by
    rw [hu,hv,hb] at hX1
    unfold solveU solveV solveB at hX1
    unfold solveD
    linear_combination hX1
  have hg : (z 10) = solveG (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G/2 := by
    rw [hu,hv,hb] at hY1
    unfold solveU solveV solveB at hY1
    unfold solveG
    linear_combination -hY1/2
  refine ⟨⟨hu,hv,hb,hd, hg⟩,?_⟩
  rw [hu,hv,hb,hd] at hY2
  unfold solveU solveV solveB solveD at hY2
  have h : (G+F^2)*(z 2-planeT (z 5) (z 1) (z 4) (z 3) F (z 0) G/2)=0 := by
    unfold planeT
    linear_combination -hY2/2
  rcases mul_eq_zero.mp h with h|h
  · left
    linear_combination h
  exact Or.inr (sub_eq_zero.mp h)

#print axioms separate
#print axioms solved
#print axioms solve_axes
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {E : Type} [Field E]

open MultiplicationBudget.StagesB
variable [CharZero E]
def mixedTop (z : Source E) (F : E) : E :=
  -6*(z 16*z 24)+(6*z 5+6*z 1)*(z 15*z 24+z 16*z 23)+
    (((z 5)*(((z 4)*((4:ℕ):E))+(((z 1)*(-((19:ℕ):E)))+(((z 5)*(-((15:ℕ):E)))+(F*((2:ℕ):E))))))+(((z 4)*(((z 4)*((6:ℕ):E))+((z 1)*(-((18:ℕ):E)))))+(((z 0)*((6:ℕ):E))+((z 1)*((z 1)*((6:ℕ):E))))))*(z 15*z 23)

theorem mixed4 (z : Source E) (hz : ZeroRows z) (hx : ZeroRows (exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hs : solved z F G) :
    mixedTop z F = 0 := by
  obtain ⟨hu,_⟩ := hs
  have h : hRow z 4 = 0 := hz.2 (4:Fin 7)
  have hbase (i : Fin 31) (hi : i.val < 13) : exchange z i = z i := by
    simp [exchange,srcSwap,hi]
  have h13 : z 13 = head21 (exchange z) := head_eq21 _ hx
  have h14 : z 14 = head22 (exchange z) := head_eq22 _ hx
  have h18 : z 18 = head26 (exchange z) := head_eq26 _ hx
  have hm : exchange z 23 = z 15 := rfl
  have hn : exchange z 24 = z 16 := rfl
  have hq : exchange z 25 = z 17 := rfl
  rw [hRow,head_eq29 z hz,head_eq30 z hz] at h
  unfold head29 head30 at h
  rw [head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,h13,h14,h18] at h
  unfold head21 head22 head26 at h
  simp (disch := decide) only [hbase,hm,hn,hq] at h
  rw [hf,ho,hu] at h
  unfold solveU at h
  unfold mixedTop
  linear_combination h

#print axioms mixed4

theorem mixed3 (z : Source E) (hz : ZeroRows z) (hx : ZeroRows (exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hs : solved z F G) (h0 : mixedTop z F = 0) :
    openA0 (z 5) (z 1) (z 4) F (z 0)*(6*(z 15*z 24+z 16*z 23))+
      openB0 (z 5) (z 1) (z 4) (z 3) F (z 0) G*(z 15*z 23)=0 := by
  obtain ⟨hu,hv,_⟩ := hs
  have h : hRow z 3 = 0 := hz.2 (3:Fin 7)
  have hbase (i : Fin 31) (hi : i.val < 13) : exchange z i = z i := by
    simp [exchange,srcSwap,hi]
  have h13 : z 13 = head21 (exchange z) := head_eq21 _ hx
  have h14 : z 14 = head22 (exchange z) := head_eq22 _ hx
  have h18 : z 18 = head26 (exchange z) := head_eq26 _ hx
  have hm : exchange z 23 = z 15 := rfl
  have hn : exchange z 24 = z 16 := rfl
  have hq : exchange z 25 = z 17 := rfl
  rw [hRow,head_eq29 z hz,head_eq30 z hz] at h
  unfold head29 head30 at h
  rw [head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,h13,h14,h18] at h
  unfold head21 head22 head26 at h
  simp (disch := decide) only [hbase,hm,hn,hq] at h
  rw [hf,ho,hu,hv] at h
  unfold solveU solveV at h
  unfold mixedTop at h0
  unfold openA0 openB0
  linear_combination 6*h+(((z 4)*(-((12:ℕ):E)))+(((z 1)*((6:ℕ):E))+((z 5)*(-((6:ℕ):E)))))*h0

#print axioms mixed3

theorem mixed2 (z : Source E) (hz : ZeroRows z) (hx : ZeroRows (exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hs : solved z F G) (h0 : mixedTop z F = 0) :
    openA1 (z 5) (z 1) (z 4) (z 3) F (z 0) G*(6*(z 15*z 24+z 16*z 23))+
      openB1 (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G*(z 15*z 23)=0 := by
  obtain ⟨hu,hv,hb,_⟩ := hs
  have h : hRow z 2 = 0 := hz.2 (2:Fin 7)
  have hbase (i : Fin 31) (hi : i.val < 13) : exchange z i = z i := by
    simp [exchange,srcSwap,hi]
  have h13 : z 13 = head21 (exchange z) := head_eq21 _ hx
  have h14 : z 14 = head22 (exchange z) := head_eq22 _ hx
  have h18 : z 18 = head26 (exchange z) := head_eq26 _ hx
  have h19 : z 19 = head27 (exchange z) := head_eq27 _ hx
  have hm : exchange z 23 = z 15 := rfl
  have hn : exchange z 24 = z 16 := rfl
  have hq : exchange z 25 = z 17 := rfl
  rw [hRow,head_eq29 z hz,head_eq30 z hz] at h
  unfold head29 head30 at h
  rw [head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,head_eq27 z hz,h13,h14,h18,h19] at h
  unfold head21 head22 head26 head27 at h
  simp (disch := decide) only [hbase,hm,hn,hq] at h
  rw [hf,ho,hu,hv,hb] at h
  unfold solveU solveV solveB at h
  unfold mixedTop at h0
  unfold openA1 openB1
  linear_combination 6*h+(((z 1)*(((z 4)*((4:ℕ):E))+(((z 1)*((4:ℕ):E))+(((z 5)*(-((6:ℕ):E)))+(F*(-((4:ℕ):E)))))))+((F*(((z 4)*((4:ℕ):E))+(((z 5)*(-((6:ℕ):E)))+(F*(-((2:ℕ):E))))))+(((z 4)*((z 4)*(-((8:ℕ):E))))+((z 0)*(-((6:ℕ):E))))))*h0

#print axioms mixed2

theorem mixed1 (z : Source E) (hz : ZeroRows z) (hx : ZeroRows (exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hs : solved z F G) (h0 : mixedTop z F = 0) :
    openA2 (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G*(6*(z 15*z 24+z 16*z 23))+
      openB2 (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G*(z 15*z 23)=0 := by
  obtain ⟨hu,hv,hb,hd,_⟩ := hs
  have h : hRow z 1 = 0 := hz.2 (1:Fin 7)
  have hbase (i : Fin 31) (hi : i.val < 13) : exchange z i = z i := by
    simp [exchange,srcSwap,hi]
  have h13 : z 13 = head21 (exchange z) := head_eq21 _ hx
  have h14 : z 14 = head22 (exchange z) := head_eq22 _ hx
  have h18 : z 18 = head26 (exchange z) := head_eq26 _ hx
  have h19 : z 19 = head27 (exchange z) := head_eq27 _ hx
  have hm : exchange z 23 = z 15 := rfl
  have hn : exchange z 24 = z 16 := rfl
  have hq : exchange z 25 = z 17 := rfl
  rw [hRow,head_eq29 z hz,head_eq30 z hz] at h
  unfold head29 head30 at h
  rw [head_eq21 z hz,head_eq22 z hz,head_eq26 z hz,head_eq27 z hz,h13,h14,h18,h19] at h
  unfold head21 head22 head26 head27 at h
  simp (disch := decide) only [hbase,hm,hn,hq] at h
  rw [hf,ho,hu,hv,hb,hd] at h
  unfold solveU solveV solveB solveD at h
  unfold mixedTop at h0
  unfold openA2 openB2
  linear_combination 6*h+(((z 5)*(((z 4)*(((z 4)*(-((4:ℕ):E)))+(((z 1)*((2:ℕ):E))+(((z 5)*((6:ℕ):E))+(F*((8:ℕ):E))))))+(((z 1)*(((z 1)*((2:ℕ):E))+(((z 5)*(-((6:ℕ):E)))+(F*(-((14:ℕ):E))))))+((F*(((z 5)*(-((6:ℕ):E)))+(F*(-((6:ℕ):E)))))+(((z 3)*((6:ℕ):E))+(((z 0)*(-((12:ℕ):E)))+(G*(-((2:ℕ):E)))))))))+(((z 1)*(((z 4)*(((z 4)*((4:ℕ):E))+(((z 1)*(-((8:ℕ):E)))+(F*(-((8:ℕ):E))))))+(((z 1)*(((z 1)*((4:ℕ):E))+(F*((8:ℕ):E))))+(((z 3)*((12:ℕ):E))+(F*(F*(-((2:ℕ):E))))))))+(((z 3)*(((z 4)*(-((12:ℕ):E)))+(F*((12:ℕ):E))))+((z 0)*(F*(-((12:ℕ):E)))))))*h0

#print axioms mixed1


theorem open_response (z : Source E) (hz : ZeroRows z) (hx : ZeroRows (exchange z))
    (F G : E) (hf : z 25=F*z 24+G*z 23) (ho : z 17=F*z 16+G*z 15)
    (hs : solved z F G) (hd : z 16*z 23 ≠ z 15*z 24) :
    transverse (z 5) (z 1) (z 4) (z 3) F (z 0) (z 2) G := by
  have h0 := mixed4 z hz hx F G hf ho hs
  refine ⟨6*(z 15*z 24+z 16*z 23),z 15*z 23,?_,mixed3 z hz hx F G hf ho hs h0,
    mixed2 z hz hx F G hf ho hs h0,mixed1 z hz hx F G hf ho hs h0⟩
  by_cases h : z 15*z 23=0
  · left
    apply mul_ne_zero (by norm_num)
    intro hh
    apply hd
    rcases mul_eq_zero.mp h with e|e
    · rw [e] at hh ⊢
      linear_combination hh
    rw [e] at hh ⊢
    linear_combination -hh
  exact Or.inr h

#print axioms mixedTop
#print axioms open_response
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
