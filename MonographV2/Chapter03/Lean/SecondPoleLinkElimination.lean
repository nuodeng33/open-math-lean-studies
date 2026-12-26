import QuarterRankGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A relation used to transport polynomial formulas and linear pivots. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MvPolynomial Set
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {E : Type} [Field E]

structure Closed (R : E → E → Prop) : Prop where
  nat : ∀ n : ℕ, R n n
  mul : ∀ {a b x y}, R a b → R x y → R (a*x) (b*y)
  add : ∀ {a b x y}, R a b → R x y → R (a+x) (b+y)
  neg : ∀ {a b}, R a b → R (-a) (-b)
  inv : ∀ {a b}, R a b → a ≠ 0 → b ≠ 0 → R a⁻¹ b⁻¹

theorem Closed.pivot {R : E → E → Prop} (g : Closed R)
    {a b c d z w : E} (ha : R a b) (hc : R c d) (h : a ≠ 0) (h' : b ≠ 0)
    (hz : a*z+c=0) (hw : b*w+d=0) : R z w := by
  have h₁ : z = -c/a := (eq_div_iff h).mpr (by linear_combination hz)
  have h₂ : w = -d/b := (eq_div_iff h').mpr (by linear_combination hw)
  rw [h₁,h₂,div_eq_mul_inv,div_eq_mul_inv]
  exact g.mul (g.neg hc) (g.inv ha h h')

variable [Algebra ℚ E]

theorem closed_mem (K : IntermediateField ℚ E) : Closed (fun a _ => a ∈ K) where
  nat := fun n => K.natCast_mem n
  mul := fun x y => K.mul_mem x y
  add := fun x y => K.add_mem x y
  neg := fun x => K.neg_mem x
  inv := fun x _ _ => K.inv_mem x

/-- The second evaluation is at the all-ones sample. The denominator must be
nonzero at both points, even in the exceptional linear charts. -/
def sample (p : Fin 8 → E) (x y : E) : Prop :=
  let q : Fin 8 → E := fun _ => 1
  ∃ A B : MvPolynomial (Fin 8) ℚ, aeval p B ≠ 0 ∧ aeval q B ≠ 0 ∧
    aeval p A = x*aeval p B ∧ aeval q A = y*aeval q B

theorem sample_input (p : Fin 8 → E) (i : Fin 8) : sample p (p i) 1 := by
  exact ⟨X i,1,by simp,by simp,by simp,by simp⟩

theorem sample_zero (p : Fin 8 → E) (hp : AlgebraicIndependent ℚ p)
    {x y : E} (h : sample p x y) (hx : x = 0) : y = 0 := by
  obtain ⟨A,B,_,hB,hx',hy'⟩ := h
  rw [hx,zero_mul] at hx'
  have ha : A = 0 := (algebraicIndependent_iff_injective_aeval.mp hp)
    (hx'.trans (map_zero _).symm)
  rw [ha,map_zero] at hy'
  exact (mul_eq_zero.mp hy'.symm).resolve_right hB

theorem closed_sample (p : Fin 8 → E) : Closed (sample p) where
  nat n := ⟨n,1,by simp,by simp,by simp,by simp⟩
  mul := by
    rintro a b x y ⟨A,B,hB,hB',ha,hb⟩ ⟨C,D,hD,hD',hx,hy⟩
    exact ⟨A*C,B*D,by rw [map_mul];exact mul_ne_zero hB hD,
      by rw [map_mul];exact mul_ne_zero hB' hD',
      by rw [map_mul,map_mul,ha,hx];ring,by rw [map_mul,map_mul,hb,hy];ring⟩
  add := by
    rintro a b x y ⟨A,B,hB,hB',ha,hb⟩ ⟨C,D,hD,hD',hx,hy⟩
    exact ⟨A*D+C*B,B*D,by rw [map_mul];exact mul_ne_zero hB hD,
      by rw [map_mul];exact mul_ne_zero hB' hD',
      by rw [map_add,map_mul,map_mul,map_mul,ha,hx];ring,
      by rw [map_add,map_mul,map_mul,map_mul,hb,hy];ring⟩
  neg := by
    rintro a b ⟨A,B,hB,hB',ha,hb⟩
    exact ⟨-A,B,hB,hB',by rw [map_neg,ha,neg_mul],by rw [map_neg,hb,neg_mul]⟩
  inv := by
    rintro a b ⟨A,B,hB,hB',ha,hb⟩ h₁ h₂
    exact ⟨B,A,by rw [ha];exact mul_ne_zero h₁ hB,by rw [hb];exact mul_ne_zero h₂ hB',
      by rw [ha,inv_mul_cancel_left₀ h₁],by rw [hb,inv_mul_cancel_left₀ h₂]⟩

#print axioms Closed
#print axioms Closed.pivot
#print axioms closed_mem
#print axioms sample
#print axioms sample_input
#print axioms sample_zero
#print axioms closed_sample
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Integer Horner forms. The identities with the original projection
are proved separately on the normalized directions. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {E : Type} [Field E]

def pairU (a c p n r k : E) : E :=
  ((c*((p*((22:ℕ):E))+((n*(-((12:ℕ):E)))+((c*(-((10:ℕ):E)))+(a*((21:ℕ):E))))))+((a*((p*(-((6:ℕ):E)))+((n*(-((12:ℕ):E)))+(a*((15:ℕ):E)))))+((r*(-((4:ℕ):E)))+((p*(p*(-((6:ℕ):E))))+((n*(n*((6:ℕ):E)))+(k*(-((2:ℕ):E))))))))

theorem pairU_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r k a₀ c₀ p₀ n₀ r₀ k₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) (hk : R k k₀) :
    R (pairU a c p n r k) (pairU a₀ c₀ p₀ n₀ r₀ k₀) :=
  (g.add (g.mul hc (g.add (g.mul hp (g.nat 22)) (g.add (g.mul hn (g.neg (g.nat 12))) (g.add (g.mul hc (g.neg (g.nat 10))) (g.mul ha (g.nat 21)))))) (g.add (g.mul ha (g.add (g.mul hp (g.neg (g.nat 6))) (g.add (g.mul hn (g.neg (g.nat 12))) (g.mul ha (g.nat 15))))) (g.add (g.mul hr (g.neg (g.nat 4))) (g.add (g.mul hp (g.mul hp (g.neg (g.nat 6)))) (g.add (g.mul hn (g.mul hn (g.nat 6))) (g.mul hk (g.neg (g.nat 2))))))))

theorem pairU_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r k : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) (hk : k ∈ K) : pairU a c p n r k ∈ K :=
  pairU_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) (k₀ := k) ha hc hp hn hr hk

#print axioms pairU_mem
#print axioms pairU
#print axioms pairU_rel

def pairB (a c p n r k f t : E) : E :=
  ((p*((p*((p*((p*(-((52:ℕ):E)))+((n*((44:ℕ):E))+((c*((202:ℕ):E))+(a*(-((98:ℕ):E)))))))+((n*((n*((44:ℕ):E))+((c*(-((162:ℕ):E)))+(a*(-((134:ℕ):E))))))+((c*((c*(-((292:ℕ):E)))+(a*((428:ℕ):E))))+((r*(-((24:ℕ):E)))+((k*(-((36:ℕ):E)))+((f*((16:ℕ):E))+(a*(a*((240:ℕ):E))))))))))+((n*((n*((n*(-((12:ℕ):E)))+((c*(-((94:ℕ):E)))+(a*((58:ℕ):E)))))+((c*((c*((162:ℕ):E))+(a*((368:ℕ):E))))+((r*(-((24:ℕ):E)))+((k*((60:ℕ):E))+((f*((8:ℕ):E))+(a*(a*(-((126:ℕ):E))))))))))+((c*((c*((c*((204:ℕ):E))+(a*(-((601:ℕ):E)))))+((r*((152:ℕ):E))+((k*(-((50:ℕ):E)))+((f*(-((80:ℕ):E)))+(a*(a*(-((798:ℕ):E)))))))))+(a*((r*(-((72:ℕ):E)))+((k*(-((66:ℕ):E)))+((f*((28:ℕ):E))+(a*(a*((279:ℕ):E)))))))))))+((n*((n*((n*((n*(-((24:ℕ):E)))+((c*((54:ℕ):E))+(a*((174:ℕ):E)))))+((c*((c*((50:ℕ):E))+(a*(-((424:ℕ):E)))))+((r*((48:ℕ):E))+((k*(-((12:ℕ):E)))+((f*(-((24:ℕ):E)))+(a*(a*(-((582:ℕ):E))))))))))+((c*((c*((c*(-((74:ℕ):E)))+(a*(-((27:ℕ):E)))))+((r*(-((72:ℕ):E)))+((k*((42:ℕ):E))+((f*((40:ℕ):E))+(a*(a*((1110:ℕ):E))))))))+(a*((r*(-((84:ℕ):E)))+((k*(-((54:ℕ):E)))+((f*((44:ℕ):E))+(a*(a*((855:ℕ):E))))))))))+((a*((a*((c*((c*((153:ℕ):E))+(a*(-((1125:ℕ):E)))))+((r*((240:ℕ):E))+((k*((30:ℕ):E))+((f*(-((90:ℕ):E)))+(a*(a*(-((675:ℕ):E)))))))))+((c*((r*((192:ℕ):E))+((f*(-((98:ℕ):E)))+(c*(c*((241:ℕ):E))))))+(t*((72:ℕ):E)))))+((r*((r*(-((28:ℕ):E)))+((k*((8:ℕ):E))+((f*((24:ℕ):E))+(c*(c*(-((80:ℕ):E))))))))+((c*(c*((k*((26:ℕ):E))+((f*((40:ℕ):E))+(c*(c*(-((50:ℕ):E))))))))+((k*(k*((8:ℕ):E)))+(f*(f*(-((4:ℕ):E))))))))))

theorem pairB_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r k f t a₀ c₀ p₀ n₀ r₀ k₀ f₀ t₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) (hk : R k k₀) (hf : R f f₀) (ht : R t t₀) :
    R (pairB a c p n r k f t) (pairB a₀ c₀ p₀ n₀ r₀ k₀ f₀ t₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 52))) (g.add (g.mul hn (g.nat 44)) (g.add (g.mul hc (g.nat 202)) (g.mul ha (g.neg (g.nat 98))))))) (g.add (g.mul hn (g.add (g.mul hn (g.nat 44)) (g.add (g.mul hc (g.neg (g.nat 162))) (g.mul ha (g.neg (g.nat 134)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 292))) (g.mul ha (g.nat 428)))) (g.add (g.mul hr (g.neg (g.nat 24))) (g.add (g.mul hk (g.neg (g.nat 36))) (g.add (g.mul hf (g.nat 16)) (g.mul ha (g.mul ha (g.nat 240)))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 12))) (g.add (g.mul hc (g.neg (g.nat 94))) (g.mul ha (g.nat 58))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 162)) (g.mul ha (g.nat 368)))) (g.add (g.mul hr (g.neg (g.nat 24))) (g.add (g.mul hk (g.nat 60)) (g.add (g.mul hf (g.nat 8)) (g.mul ha (g.mul ha (g.neg (g.nat 126)))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 204)) (g.mul ha (g.neg (g.nat 601))))) (g.add (g.mul hr (g.nat 152)) (g.add (g.mul hk (g.neg (g.nat 50))) (g.add (g.mul hf (g.neg (g.nat 80))) (g.mul ha (g.mul ha (g.neg (g.nat 798))))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 72))) (g.add (g.mul hk (g.neg (g.nat 66))) (g.add (g.mul hf (g.nat 28)) (g.mul ha (g.mul ha (g.nat 279))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 24))) (g.add (g.mul hc (g.nat 54)) (g.mul ha (g.nat 174))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 50)) (g.mul ha (g.neg (g.nat 424))))) (g.add (g.mul hr (g.nat 48)) (g.add (g.mul hk (g.neg (g.nat 12))) (g.add (g.mul hf (g.neg (g.nat 24))) (g.mul ha (g.mul ha (g.neg (g.nat 582)))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 74))) (g.mul ha (g.neg (g.nat 27))))) (g.add (g.mul hr (g.neg (g.nat 72))) (g.add (g.mul hk (g.nat 42)) (g.add (g.mul hf (g.nat 40)) (g.mul ha (g.mul ha (g.nat 1110)))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 84))) (g.add (g.mul hk (g.neg (g.nat 54))) (g.add (g.mul hf (g.nat 44)) (g.mul ha (g.mul ha (g.nat 855)))))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hc (g.nat 153)) (g.mul ha (g.neg (g.nat 1125))))) (g.add (g.mul hr (g.nat 240)) (g.add (g.mul hk (g.nat 30)) (g.add (g.mul hf (g.neg (g.nat 90))) (g.mul ha (g.mul ha (g.neg (g.nat 675))))))))) (g.add (g.mul hc (g.add (g.mul hr (g.nat 192)) (g.add (g.mul hf (g.neg (g.nat 98))) (g.mul hc (g.mul hc (g.nat 241)))))) (g.mul ht (g.nat 72))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 28))) (g.add (g.mul hk (g.nat 8)) (g.add (g.mul hf (g.nat 24)) (g.mul hc (g.mul hc (g.neg (g.nat 80)))))))) (g.add (g.mul hc (g.mul hc (g.add (g.mul hk (g.nat 26)) (g.add (g.mul hf (g.nat 40)) (g.mul hc (g.mul hc (g.neg (g.nat 50)))))))) (g.add (g.mul hk (g.mul hk (g.nat 8))) (g.mul hf (g.mul hf (g.neg (g.nat 4))))))))))

theorem pairB_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r k f t : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) (hk : k ∈ K) (hf : f ∈ K) (ht : t ∈ K) : pairB a c p n r k f t ∈ K :=
  pairB_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) (k₀ := k) (f₀ := f) (t₀ := t) ha hc hp hn hr hk hf ht

#print axioms pairB_mem
#print axioms pairB
#print axioms pairB_rel

def pairL (a c p n : E) : E :=
  ((p*(-((30:ℕ):E)))+((n*((36:ℕ):E))+((c*((9:ℕ):E))+(a*(-((51:ℕ):E))))))

theorem pairL_rel {R : E → E → Prop} (g : Closed R)
    {a c p n a₀ c₀ p₀ n₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) :
    R (pairL a c p n) (pairL a₀ c₀ p₀ n₀) :=
  (g.add (g.mul hp (g.neg (g.nat 30))) (g.add (g.mul hn (g.nat 36)) (g.add (g.mul hc (g.nat 9)) (g.mul ha (g.neg (g.nat 51))))))

theorem pairL_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) : pairL a c p n ∈ K :=
  pairL_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) ha hc hp hn

#print axioms pairL_mem
#print axioms pairL
#print axioms pairL_rel

def pairI (a c p n r : E) : E :=
  ((a*((p*((p*(-((146:ℕ):E)))+((n*((8:ℕ):E))+((c*((406:ℕ):E))+(a*((24:ℕ):E))))))+((n*((n*((138:ℕ):E))+((c*(-((284:ℕ):E)))+(a*(-((192:ℕ):E))))))+((c*((c*(-((137:ℕ):E)))+(a*((156:ℕ):E))))+((r*((24:ℕ):E))+(a*(a*((99:ℕ):E))))))))+((p*((p*((p*(-((60:ℕ):E)))+((n*((72:ℕ):E))+(c*((198:ℕ):E)))))+((n*((n*((36:ℕ):E))+(c*(-((288:ℕ):E)))))+(c*(c*(-((138:ℕ):E)))))))+((n*((n*((n*(-((48:ℕ):E)))+(c*((90:ℕ):E))))+(c*(c*((108:ℕ):E)))))+(c*(c*(c*((30:ℕ):E)))))))

theorem pairI_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r a₀ c₀ p₀ n₀ r₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) :
    R (pairI a c p n r) (pairI a₀ c₀ p₀ n₀ r₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 146))) (g.add (g.mul hn (g.nat 8)) (g.add (g.mul hc (g.nat 406)) (g.mul ha (g.nat 24)))))) (g.add (g.mul hn (g.add (g.mul hn (g.nat 138)) (g.add (g.mul hc (g.neg (g.nat 284))) (g.mul ha (g.neg (g.nat 192)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 137))) (g.mul ha (g.nat 156)))) (g.add (g.mul hr (g.nat 24)) (g.mul ha (g.mul ha (g.nat 99)))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 60))) (g.add (g.mul hn (g.nat 72)) (g.mul hc (g.nat 198))))) (g.add (g.mul hn (g.add (g.mul hn (g.nat 36)) (g.mul hc (g.neg (g.nat 288))))) (g.mul hc (g.mul hc (g.neg (g.nat 138))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 48))) (g.mul hc (g.nat 90)))) (g.mul hc (g.mul hc (g.nat 108))))) (g.mul hc (g.mul hc (g.mul hc (g.nat 30)))))))

theorem pairI_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) : pairI a c p n r ∈ K :=
  pairI_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) ha hc hp hn hr

#print axioms pairI_mem
#print axioms pairI
#print axioms pairI_rel

def pairZ (a c p n r : E) : E :=
  ((p*((p*(-((8:ℕ):E)))+((n*(-((4:ℕ):E)))+((c*((40:ℕ):E))+(a*(-((90:ℕ):E)))))))+((n*((n*((12:ℕ):E))+((c*(-((20:ℕ):E)))+(a*((40:ℕ):E)))))+((c*((c*(-((20:ℕ):E)))+(a*((95:ℕ):E))))+((r*(-((12:ℕ):E)))+(a*(a*(-((105:ℕ):E))))))))

theorem pairZ_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r a₀ c₀ p₀ n₀ r₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) :
    R (pairZ a c p n r) (pairZ a₀ c₀ p₀ n₀ r₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 8))) (g.add (g.mul hn (g.neg (g.nat 4))) (g.add (g.mul hc (g.nat 40)) (g.mul ha (g.neg (g.nat 90))))))) (g.add (g.mul hn (g.add (g.mul hn (g.nat 12)) (g.add (g.mul hc (g.neg (g.nat 20))) (g.mul ha (g.nat 40))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 20))) (g.mul ha (g.nat 95)))) (g.add (g.mul hr (g.neg (g.nat 12))) (g.mul ha (g.mul ha (g.neg (g.nat 105))))))))

theorem pairZ_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) : pairZ a c p n r ∈ K :=
  pairZ_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) ha hc hp hn hr

#print axioms pairZ_mem
#print axioms pairZ
#print axioms pairZ_rel

def pairJ (a c p n r k f : E) : E :=
  ((p*((p*((p*((p*((p*((520:ℕ):E))+((n*(-((704:ℕ):E)))+((c*(-((2120:ℕ):E)))+(a*((1648:ℕ):E))))))+((n*((n*(-((176:ℕ):E)))+((c*((2524:ℕ):E))+(a*((124:ℕ):E)))))+((c*((c*((3298:ℕ):E))+(a*(-((6176:ℕ):E)))))+((r*(-((176:ℕ):E)))+((k*((600:ℕ):E))+((f*(-((160:ℕ):E)))+(a*(a*(-((1074:ℕ):E)))))))))))+((n*((n*((n*((288:ℕ):E))+((c*((316:ℕ):E))+(a*(-((1692:ℕ):E))))))+((c*((c*(-((2478:ℕ):E)))+(a*(-((456:ℕ):E)))))+((r*((512:ℕ):E))+((k*(-((912:ℕ):E)))+((f*((112:ℕ):E))+(a*(a*((4302:ℕ):E)))))))))+((c*((c*((c*(-((2980:ℕ):E)))+(a*((7842:ℕ):E))))+((r*(-((120:ℕ):E)))+((k*(-((648:ℕ):E)))+((f*((880:ℕ):E))+(a*(a*((4824:ℕ):E))))))))+(a*((r*(-((296:ℕ):E)))+((k*((1752:ℕ):E))+((f*(-((504:ℕ):E)))+(a*(a*(-((6030:ℕ):E))))))))))))+((n*((n*((n*((n*((168:ℕ):E))+((c*(-((636:ℕ):E)))+(a*(-((1244:ℕ):E))))))+((c*((c*(-((1286:ℕ):E)))+(a*((6012:ℕ):E))))+((r*(-((336:ℕ):E)))+((k*((240:ℕ):E))+((f*((288:ℕ):E))+(a*(a*((4338:ℕ):E)))))))))+((c*((c*((c*((1790:ℕ):E))+(a*((1810:ℕ):E))))+((r*(-((376:ℕ):E)))+((k*((300:ℕ):E))+((f*(-((1192:ℕ):E)))+(a*(a*(-((19590:ℕ):E)))))))))+(a*((r*((480:ℕ):E))+((k*(-((420:ℕ):E)))+((f*(-((264:ℕ):E)))+(a*(a*(-((4986:ℕ):E)))))))))))+((c*((c*((c*((c*((1400:ℕ):E))+(a*(-((5575:ℕ):E)))))+((r*((456:ℕ):E))+((k*((450:ℕ):E))+((f*(-((800:ℕ):E)))+(a*(a*(-((3825:ℕ):E)))))))))+(a*((r*((48:ℕ):E))+((k*(-((1500:ℕ):E)))+((f*((2240:ℕ):E))+(a*(a*((22995:ℕ):E)))))))))+((r*((r*((216:ℕ):E))+((k*(-((240:ℕ):E)))+((f*(-((272:ℕ):E)))+(a*(a*(-((1368:ℕ):E))))))))+((a*(a*((k*((450:ℕ):E))+((f*((480:ℕ):E))+(a*(a*((2565:ℕ):E)))))))+(f*(f*((40:ℕ):E)))))))))+((c*((n*((n*((n*((n*(-((84:ℕ):E)))+((c*((786:ℕ):E))+(a*(-((868:ℕ):E))))))+((c*((c*((270:ℕ):E))+(a*(-((4464:ℕ):E)))))+((r*((336:ℕ):E))+((k*((216:ℕ):E))+((f*((312:ℕ):E))+(a*(a*((6462:ℕ):E)))))))))+((c*((c*((c*(-((550:ℕ):E)))+(a*((385:ℕ):E))))+((r*(-((136:ℕ):E)))+((k*(-((90:ℕ):E)))+((f*((600:ℕ):E))+(a*(a*((10665:ℕ):E))))))))+(a*((r*(-((732:ℕ):E)))+((k*(-((420:ℕ):E)))+((f*(-((1320:ℕ):E)))+(a*(a*(-((14985:ℕ):E)))))))))))+((c*((c*((c*((c*(-((250:ℕ):E)))+(a*((1475:ℕ):E))))+((r*(-((160:ℕ):E)))+((k*(-((150:ℕ):E)))+((f*((200:ℕ):E))+(a*(a*(-((150:ℕ):E)))))))))+(a*((r*((344:ℕ):E))+((k*((750:ℕ):E))+((f*(-((1050:ℕ):E)))+(a*(a*(-((10800:ℕ):E))))))))))+((r*((r*(-((108:ℕ):E)))+((k*((24:ℕ):E))+((f*((152:ℕ):E))+(a*(a*((1248:ℕ):E)))))))+((a*(a*((k*(-((450:ℕ):E)))+((f*((900:ℕ):E))+(a*(a*((10800:ℕ):E)))))))+(f*(f*(-((36:ℕ):E)))))))))+((a*((n*((n*((n*((n*((1164:ℕ):E))+(a*(-((5694:ℕ):E)))))+((r*((120:ℕ):E))+((k*(-((744:ℕ):E)))+((f*((800:ℕ):E))+(a*(a*((13500:ℕ):E))))))))+(a*((r*((684:ℕ):E))+((k*((2070:ℕ):E))+((f*(-((1440:ℕ):E)))+(a*(a*(-((16875:ℕ):E))))))))))+((r*((r*((180:ℕ):E))+((k*(-((456:ℕ):E)))+((f*(-((344:ℕ):E)))+(a*(a*(-((1944:ℕ):E))))))))+((a*(a*((k*(-((1350:ℕ):E)))+((f*((1350:ℕ):E))+(a*(a*((10125:ℕ):E)))))))+(f*(f*((44:ℕ):E)))))))+(n*((r*((r*(-((168:ℕ):E)))+((k*((336:ℕ):E))+(f*((240:ℕ):E)))))+((n*(n*((n*(n*(-((96:ℕ):E))))+((k*((24:ℕ):E))+(f*(-((240:ℕ):E)))))))+(f*(f*(-((24:ℕ):E))))))))))

theorem pairJ_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r k f a₀ c₀ p₀ n₀ r₀ k₀ f₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) (hk : R k k₀) (hf : R f f₀) :
    R (pairJ a c p n r k f) (pairJ a₀ c₀ p₀ n₀ r₀ k₀ f₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 520)) (g.add (g.mul hn (g.neg (g.nat 704))) (g.add (g.mul hc (g.neg (g.nat 2120))) (g.mul ha (g.nat 1648)))))) (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 176))) (g.add (g.mul hc (g.nat 2524)) (g.mul ha (g.nat 124))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 3298)) (g.mul ha (g.neg (g.nat 6176))))) (g.add (g.mul hr (g.neg (g.nat 176))) (g.add (g.mul hk (g.nat 600)) (g.add (g.mul hf (g.neg (g.nat 160))) (g.mul ha (g.mul ha (g.neg (g.nat 1074))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.nat 288)) (g.add (g.mul hc (g.nat 316)) (g.mul ha (g.neg (g.nat 1692)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 2478))) (g.mul ha (g.neg (g.nat 456))))) (g.add (g.mul hr (g.nat 512)) (g.add (g.mul hk (g.neg (g.nat 912))) (g.add (g.mul hf (g.nat 112)) (g.mul ha (g.mul ha (g.nat 4302))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 2980))) (g.mul ha (g.nat 7842)))) (g.add (g.mul hr (g.neg (g.nat 120))) (g.add (g.mul hk (g.neg (g.nat 648))) (g.add (g.mul hf (g.nat 880)) (g.mul ha (g.mul ha (g.nat 4824)))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 296))) (g.add (g.mul hk (g.nat 1752)) (g.add (g.mul hf (g.neg (g.nat 504))) (g.mul ha (g.mul ha (g.neg (g.nat 6030)))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.nat 168)) (g.add (g.mul hc (g.neg (g.nat 636))) (g.mul ha (g.neg (g.nat 1244)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 1286))) (g.mul ha (g.nat 6012)))) (g.add (g.mul hr (g.neg (g.nat 336))) (g.add (g.mul hk (g.nat 240)) (g.add (g.mul hf (g.nat 288)) (g.mul ha (g.mul ha (g.nat 4338))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 1790)) (g.mul ha (g.nat 1810)))) (g.add (g.mul hr (g.neg (g.nat 376))) (g.add (g.mul hk (g.nat 300)) (g.add (g.mul hf (g.neg (g.nat 1192))) (g.mul ha (g.mul ha (g.neg (g.nat 19590))))))))) (g.mul ha (g.add (g.mul hr (g.nat 480)) (g.add (g.mul hk (g.neg (g.nat 420))) (g.add (g.mul hf (g.neg (g.nat 264))) (g.mul ha (g.mul ha (g.neg (g.nat 4986))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 1400)) (g.mul ha (g.neg (g.nat 5575))))) (g.add (g.mul hr (g.nat 456)) (g.add (g.mul hk (g.nat 450)) (g.add (g.mul hf (g.neg (g.nat 800))) (g.mul ha (g.mul ha (g.neg (g.nat 3825))))))))) (g.mul ha (g.add (g.mul hr (g.nat 48)) (g.add (g.mul hk (g.neg (g.nat 1500))) (g.add (g.mul hf (g.nat 2240)) (g.mul ha (g.mul ha (g.nat 22995))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 216)) (g.add (g.mul hk (g.neg (g.nat 240))) (g.add (g.mul hf (g.neg (g.nat 272))) (g.mul ha (g.mul ha (g.neg (g.nat 1368)))))))) (g.add (g.mul ha (g.mul ha (g.add (g.mul hk (g.nat 450)) (g.add (g.mul hf (g.nat 480)) (g.mul ha (g.mul ha (g.nat 2565))))))) (g.mul hf (g.mul hf (g.nat 40))))))))) (g.add (g.mul hc (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 84))) (g.add (g.mul hc (g.nat 786)) (g.mul ha (g.neg (g.nat 868)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 270)) (g.mul ha (g.neg (g.nat 4464))))) (g.add (g.mul hr (g.nat 336)) (g.add (g.mul hk (g.nat 216)) (g.add (g.mul hf (g.nat 312)) (g.mul ha (g.mul ha (g.nat 6462))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 550))) (g.mul ha (g.nat 385)))) (g.add (g.mul hr (g.neg (g.nat 136))) (g.add (g.mul hk (g.neg (g.nat 90))) (g.add (g.mul hf (g.nat 600)) (g.mul ha (g.mul ha (g.nat 10665)))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 732))) (g.add (g.mul hk (g.neg (g.nat 420))) (g.add (g.mul hf (g.neg (g.nat 1320))) (g.mul ha (g.mul ha (g.neg (g.nat 14985))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 250))) (g.mul ha (g.nat 1475)))) (g.add (g.mul hr (g.neg (g.nat 160))) (g.add (g.mul hk (g.neg (g.nat 150))) (g.add (g.mul hf (g.nat 200)) (g.mul ha (g.mul ha (g.neg (g.nat 150))))))))) (g.mul ha (g.add (g.mul hr (g.nat 344)) (g.add (g.mul hk (g.nat 750)) (g.add (g.mul hf (g.neg (g.nat 1050))) (g.mul ha (g.mul ha (g.neg (g.nat 10800)))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 108))) (g.add (g.mul hk (g.nat 24)) (g.add (g.mul hf (g.nat 152)) (g.mul ha (g.mul ha (g.nat 1248))))))) (g.add (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 450))) (g.add (g.mul hf (g.nat 900)) (g.mul ha (g.mul ha (g.nat 10800))))))) (g.mul hf (g.mul hf (g.neg (g.nat 36))))))))) (g.add (g.mul ha (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.nat 1164)) (g.mul ha (g.neg (g.nat 5694))))) (g.add (g.mul hr (g.nat 120)) (g.add (g.mul hk (g.neg (g.nat 744))) (g.add (g.mul hf (g.nat 800)) (g.mul ha (g.mul ha (g.nat 13500)))))))) (g.mul ha (g.add (g.mul hr (g.nat 684)) (g.add (g.mul hk (g.nat 2070)) (g.add (g.mul hf (g.neg (g.nat 1440))) (g.mul ha (g.mul ha (g.neg (g.nat 16875)))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 180)) (g.add (g.mul hk (g.neg (g.nat 456))) (g.add (g.mul hf (g.neg (g.nat 344))) (g.mul ha (g.mul ha (g.neg (g.nat 1944)))))))) (g.add (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 1350))) (g.add (g.mul hf (g.nat 1350)) (g.mul ha (g.mul ha (g.nat 10125))))))) (g.mul hf (g.mul hf (g.nat 44))))))) (g.mul hn (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 168))) (g.add (g.mul hk (g.nat 336)) (g.mul hf (g.nat 240))))) (g.add (g.mul hn (g.mul hn (g.add (g.mul hn (g.mul hn (g.neg (g.nat 96)))) (g.add (g.mul hk (g.nat 24)) (g.mul hf (g.neg (g.nat 240))))))) (g.mul hf (g.mul hf (g.neg (g.nat 24))))))))))

theorem pairJ_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r k f : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) (hk : k ∈ K) (hf : f ∈ K) : pairJ a c p n r k f ∈ K :=
  pairJ_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) (k₀ := k) (f₀ := f) ha hc hp hn hr hk hf

#print axioms pairJ_mem
#print axioms pairJ
#print axioms pairJ_rel

def pairH (a c p n r k f : E) : E :=
  ((p*((p*((p*((p*((p*((p*((416:ℕ):E))+((n*(-((1148:ℕ):E)))+((c*(-((2004:ℕ):E)))+(a*((1116:ℕ):E))))))+((n*((n*((600:ℕ):E))+((c*((5030:ℕ):E))+(a*(-((678:ℕ):E))))))+((c*((c*((3682:ℕ):E))+(a*(-((4664:ℕ):E)))))+((r*((388:ℕ):E))+((k*((480:ℕ):E))+((f*(-((284:ℕ):E)))+(a*(a*(-((1866:ℕ):E)))))))))))+((n*((n*((n*((520:ℕ):E))+((c*(-((2396:ℕ):E)))+(a*(-((2252:ℕ):E))))))+((c*((c*(-((8104:ℕ):E)))+(a*((1700:ℕ):E))))+((r*(-((404:ℕ):E)))+((k*(-((1428:ℕ):E)))+((f*((612:ℕ):E))+(a*(a*((6924:ℕ):E)))))))))+((c*((c*((c*(-((3380:ℕ):E)))+(a*((7848:ℕ):E))))+((r*(-((1490:ℕ):E)))+((k*(-((732:ℕ):E)))+((f*((854:ℕ):E))+(a*(a*((8316:ℕ):E))))))))+(a*((r*((898:ℕ):E))+((k*((1428:ℕ):E))+((f*(-((1254:ℕ):E)))+(a*(a*(-((5472:ℕ):E))))))))))))+((n*((n*((n*((n*(-((64:ℕ):E)))+((c*(-((2372:ℕ):E)))+(a*(-((440:ℕ):E))))))+((c*((c*((3654:ℕ):E))+(a*((13860:ℕ):E))))+((r*(-((548:ℕ):E)))+((k*((1248:ℕ):E))+((f*(-((12:ℕ):E)))+(a*(a*((1386:ℕ):E)))))))))+((c*((c*((c*((6530:ℕ):E))+(a*(-((6933:ℕ):E)))))+((r*((2458:ℕ):E))+((k*((1362:ℕ):E))+((f*(-((2614:ℕ):E)))+(a*(a*(-((36576:ℕ):E)))))))))+(a*((r*((334:ℕ):E))+((k*(-((1878:ℕ):E)))+((f*((994:ℕ):E))+(a*(a*(-((1449:ℕ):E)))))))))))+((c*((c*((c*((c*((1500:ℕ):E))+(a*(-((5865:ℕ):E)))))+((r*((1308:ℕ):E))+((k*((510:ℕ):E))+((f*(-((140:ℕ):E)))+(a*(a*(-((4635:ℕ):E)))))))))+(a*((r*(-((3636:ℕ):E)))+((k*(-((1620:ℕ):E)))+((f*((4640:ℕ):E))+(a*(a*((24885:ℕ):E)))))))))+((r*((r*((48:ℕ):E))+((k*((300:ℕ):E))+((f*(-((112:ℕ):E)))+(a*(a*(-((1584:ℕ):E))))))))+((f*((k*(-((180:ℕ):E)))+((f*((128:ℕ):E))+(a*(a*(-((420:ℕ):E)))))))+(a*(a*((k*((270:ℕ):E))+(a*(a*((3915:ℕ):E))))))))))))+((n*((n*((n*((n*((n*(-((588:ℕ):E)))+((c*((1952:ℕ):E))+(a*((4528:ℕ):E)))))+((c*((c*((1996:ℕ):E))+(a*(-((13820:ℕ):E)))))+((r*((852:ℕ):E))+((k*(-((168:ℕ):E)))+((f*(-((820:ℕ):E)))+(a*(a*(-((15456:ℕ):E))))))))))+((c*((c*((c*(-((3210:ℕ):E)))+(a*(-((6622:ℕ):E)))))+((r*(-((1394:ℕ):E)))+((k*(-((372:ℕ):E)))+((f*((2926:ℕ):E))+(a*(a*((39876:ℕ):E))))))))+(a*((r*(-((1958:ℕ):E)))+((k*(-((852:ℕ):E)))+((f*((2262:ℕ):E))+(a*(a*((25056:ℕ):E))))))))))+((c*((c*((c*((c*(-((2300:ℕ):E)))+(a*((6975:ℕ):E))))+((r*(-((1154:ℕ):E)))+((k*(-((750:ℕ):E)))+((f*((254:ℕ):E))+(a*(a*((17325:ℕ):E))))))))+(a*((r*((3956:ℕ):E))+((k*((1500:ℕ):E))+((f*(-((8718:ℕ):E)))+(a*(a*(-((44595:ℕ):E))))))))))+((r*((r*(-((12:ℕ):E)))+((k*(-((372:ℕ):E)))+((f*((136:ℕ):E))+(a*(a*((4530:ℕ):E)))))))+((f*((k*((420:ℕ):E))+((f*(-((52:ℕ):E)))+(a*(a*(-((3312:ℕ):E)))))))+(a*(a*((k*((2250:ℕ):E))+(a*(a*(-((24165:ℕ):E))))))))))))+((c*((c*((c*((c*((c*(-((250:ℕ):E)))+(a*((1475:ℕ):E))))+((r*(-((460:ℕ):E)))+((k*(-((150:ℕ):E)))+((f*(-((180:ℕ):E)))+(a*(a*(-((150:ℕ):E)))))))))+(a*((r*((1737:ℕ):E))+((k*((750:ℕ):E))+((f*(-((1345:ℕ):E)))+(a*(a*(-((10800:ℕ):E))))))))))+((r*((r*(-((252:ℕ):E)))+((k*(-((78:ℕ):E)))+((f*((472:ℕ):E))+(a*(a*(-((126:ℕ):E))))))))+((f*((k*(-((150:ℕ):E)))+((f*(-((436:ℕ):E)))+(a*(a*((4830:ℕ):E))))))+(a*(a*((k*(-((450:ℕ):E)))+(a*(a*((10800:ℕ):E))))))))))+(a*((r*((r*((260:ℕ):E))+((k*((522:ℕ):E))+((f*(-((804:ℕ):E)))+(a*(a*(-((3555:ℕ):E))))))))+((f*((k*(-((510:ℕ):E)))+((f*((288:ℕ):E))+(a*(a*((2907:ℕ):E))))))+(a*(a*((k*(-((1350:ℕ):E)))+(a*(a*((10125:ℕ):E)))))))))))))+((n*((n*((n*((n*((n*((n*((264:ℕ):E))+((c*(-((210:ℕ):E)))+(a*(-((2274:ℕ):E))))))+((c*((c*(-((1228:ℕ):E)))+(a*((2924:ℕ):E))))+((r*(-((288:ℕ):E)))+((k*(-((132:ℕ):E)))+((f*((504:ℕ):E))+(a*(a*((9012:ℕ):E)))))))))+((c*((c*((c*((60:ℕ):E))+(a*((5707:ℕ):E))))+((r*((306:ℕ):E))+((k*(-((258:ℕ):E)))+((f*(-((1046:ℕ):E)))+(a*(a*(-((11616:ℕ):E)))))))))+(a*((r*((966:ℕ):E))+((k*((1302:ℕ):E))+((f*(-((2242:ℕ):E)))+(a*(a*(-((18135:ℕ):E)))))))))))+((c*((c*((c*((c*((800:ℕ):E))+(a*(-((1110:ℕ):E)))))+((r*((286:ℕ):E))+((k*((240:ℕ):E))+((f*(-((394:ℕ):E)))+(a*(a*(-((12690:ℕ):E)))))))))+(a*((r*(-((1408:ℕ):E)))+((k*((120:ℕ):E))+((f*((4422:ℕ):E))+(a*(a*((19710:ℕ):E)))))))))+((r*((r*((12:ℕ):E))+((k*((84:ℕ):E))+((f*(-((72:ℕ):E)))+(a*(a*(-((2634:ℕ):E))))))))+((f*((k*(-((276:ℕ):E)))+((f*(-((76:ℕ):E)))+(a*(a*((4356:ℕ):E))))))+(a*(a*((k*(-((2520:ℕ):E)))+(a*(a*((20250:ℕ):E)))))))))))+((c*((c*((c*((c*((c*((250:ℕ):E))+(a*(-((1475:ℕ):E)))))+((r*((90:ℕ):E))+((k*((150:ℕ):E))+((f*((290:ℕ):E))+(a*(a*((150:ℕ):E))))))))+(a*((r*(-((669:ℕ):E)))+((k*(-((750:ℕ):E)))+((f*((1341:ℕ):E))+(a*(a*((10800:ℕ):E)))))))))+((r*((r*((84:ℕ):E))+((k*(-((114:ℕ):E)))+((f*(-((184:ℕ):E)))+(a*(a*((342:ℕ):E)))))))+((f*((k*((246:ℕ):E))+((f*((236:ℕ):E))+(a*(a*(-((5238:ℕ):E)))))))+(a*(a*((k*((450:ℕ):E))+(a*(a*(-((10800:ℕ):E)))))))))))+(a*((r*((r*(-((240:ℕ):E)))+((k*((6:ℕ):E))+((f*((600:ℕ):E))+(a*(a*((2565:ℕ):E)))))))+((f*((k*((366:ℕ):E))+((f*((64:ℕ):E))+(a*(a*(-((4185:ℕ):E)))))))+(a*(a*((k*((1350:ℕ):E))+(a*(a*(-((10125:ℕ):E)))))))))))))+((c*((c*((r*((c*((c*((50:ℕ):E))+(a*(-((145:ℕ):E)))))+((r*((120:ℕ):E))+((k*((30:ℕ):E))+((f*(-((240:ℕ):E)))+(a*(a*(-((405:ℕ):E)))))))))+(f*((c*((c*((50:ℕ):E))+(a*(-((145:ℕ):E)))))+((k*((30:ℕ):E))+((f*((200:ℕ):E))+(a*(a*(-((405:ℕ):E))))))))))+(a*((r*((r*(-((260:ℕ):E)))+((k*(-((60:ℕ):E)))+((f*((630:ℕ):E))+(a*(a*((945:ℕ):E)))))))+(f*((k*(-((60:ℕ):E)))+((f*(-((510:ℕ):E)))+(a*(a*((945:ℕ):E))))))))))+((r*((a*(a*((r*(-((300:ℕ):E)))+((k*(-((90:ℕ):E)))+((f*((270:ℕ):E))+(a*(a*((675:ℕ):E))))))))+((r*((r*((60:ℕ):E))+(f*(-((156:ℕ):E)))))+(f*(f*((124:ℕ):E))))))+(f*((a*(a*((k*(-((90:ℕ):E)))+((f*(-((270:ℕ):E)))+(a*(a*((675:ℕ):E)))))))+(f*(f*(-((12:ℕ):E))))))))))

theorem pairH_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r k f a₀ c₀ p₀ n₀ r₀ k₀ f₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) (hk : R k k₀) (hf : R f f₀) :
    R (pairH a c p n r k f) (pairH a₀ c₀ p₀ n₀ r₀ k₀ f₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 416)) (g.add (g.mul hn (g.neg (g.nat 1148))) (g.add (g.mul hc (g.neg (g.nat 2004))) (g.mul ha (g.nat 1116)))))) (g.add (g.mul hn (g.add (g.mul hn (g.nat 600)) (g.add (g.mul hc (g.nat 5030)) (g.mul ha (g.neg (g.nat 678)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 3682)) (g.mul ha (g.neg (g.nat 4664))))) (g.add (g.mul hr (g.nat 388)) (g.add (g.mul hk (g.nat 480)) (g.add (g.mul hf (g.neg (g.nat 284))) (g.mul ha (g.mul ha (g.neg (g.nat 1866))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.nat 520)) (g.add (g.mul hc (g.neg (g.nat 2396))) (g.mul ha (g.neg (g.nat 2252)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 8104))) (g.mul ha (g.nat 1700)))) (g.add (g.mul hr (g.neg (g.nat 404))) (g.add (g.mul hk (g.neg (g.nat 1428))) (g.add (g.mul hf (g.nat 612)) (g.mul ha (g.mul ha (g.nat 6924))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 3380))) (g.mul ha (g.nat 7848)))) (g.add (g.mul hr (g.neg (g.nat 1490))) (g.add (g.mul hk (g.neg (g.nat 732))) (g.add (g.mul hf (g.nat 854)) (g.mul ha (g.mul ha (g.nat 8316)))))))) (g.mul ha (g.add (g.mul hr (g.nat 898)) (g.add (g.mul hk (g.nat 1428)) (g.add (g.mul hf (g.neg (g.nat 1254))) (g.mul ha (g.mul ha (g.neg (g.nat 5472)))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 64))) (g.add (g.mul hc (g.neg (g.nat 2372))) (g.mul ha (g.neg (g.nat 440)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 3654)) (g.mul ha (g.nat 13860)))) (g.add (g.mul hr (g.neg (g.nat 548))) (g.add (g.mul hk (g.nat 1248)) (g.add (g.mul hf (g.neg (g.nat 12))) (g.mul ha (g.mul ha (g.nat 1386))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 6530)) (g.mul ha (g.neg (g.nat 6933))))) (g.add (g.mul hr (g.nat 2458)) (g.add (g.mul hk (g.nat 1362)) (g.add (g.mul hf (g.neg (g.nat 2614))) (g.mul ha (g.mul ha (g.neg (g.nat 36576))))))))) (g.mul ha (g.add (g.mul hr (g.nat 334)) (g.add (g.mul hk (g.neg (g.nat 1878))) (g.add (g.mul hf (g.nat 994)) (g.mul ha (g.mul ha (g.neg (g.nat 1449))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 1500)) (g.mul ha (g.neg (g.nat 5865))))) (g.add (g.mul hr (g.nat 1308)) (g.add (g.mul hk (g.nat 510)) (g.add (g.mul hf (g.neg (g.nat 140))) (g.mul ha (g.mul ha (g.neg (g.nat 4635))))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 3636))) (g.add (g.mul hk (g.neg (g.nat 1620))) (g.add (g.mul hf (g.nat 4640)) (g.mul ha (g.mul ha (g.nat 24885))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 48)) (g.add (g.mul hk (g.nat 300)) (g.add (g.mul hf (g.neg (g.nat 112))) (g.mul ha (g.mul ha (g.neg (g.nat 1584)))))))) (g.add (g.mul hf (g.add (g.mul hk (g.neg (g.nat 180))) (g.add (g.mul hf (g.nat 128)) (g.mul ha (g.mul ha (g.neg (g.nat 420))))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.nat 270)) (g.mul ha (g.mul ha (g.nat 3915)))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 588))) (g.add (g.mul hc (g.nat 1952)) (g.mul ha (g.nat 4528))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 1996)) (g.mul ha (g.neg (g.nat 13820))))) (g.add (g.mul hr (g.nat 852)) (g.add (g.mul hk (g.neg (g.nat 168))) (g.add (g.mul hf (g.neg (g.nat 820))) (g.mul ha (g.mul ha (g.neg (g.nat 15456)))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 3210))) (g.mul ha (g.neg (g.nat 6622))))) (g.add (g.mul hr (g.neg (g.nat 1394))) (g.add (g.mul hk (g.neg (g.nat 372))) (g.add (g.mul hf (g.nat 2926)) (g.mul ha (g.mul ha (g.nat 39876)))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 1958))) (g.add (g.mul hk (g.neg (g.nat 852))) (g.add (g.mul hf (g.nat 2262)) (g.mul ha (g.mul ha (g.nat 25056)))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 2300))) (g.mul ha (g.nat 6975)))) (g.add (g.mul hr (g.neg (g.nat 1154))) (g.add (g.mul hk (g.neg (g.nat 750))) (g.add (g.mul hf (g.nat 254)) (g.mul ha (g.mul ha (g.nat 17325)))))))) (g.mul ha (g.add (g.mul hr (g.nat 3956)) (g.add (g.mul hk (g.nat 1500)) (g.add (g.mul hf (g.neg (g.nat 8718))) (g.mul ha (g.mul ha (g.neg (g.nat 44595)))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 12))) (g.add (g.mul hk (g.neg (g.nat 372))) (g.add (g.mul hf (g.nat 136)) (g.mul ha (g.mul ha (g.nat 4530))))))) (g.add (g.mul hf (g.add (g.mul hk (g.nat 420)) (g.add (g.mul hf (g.neg (g.nat 52))) (g.mul ha (g.mul ha (g.neg (g.nat 3312))))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.nat 2250)) (g.mul ha (g.mul ha (g.neg (g.nat 24165)))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 250))) (g.mul ha (g.nat 1475)))) (g.add (g.mul hr (g.neg (g.nat 460))) (g.add (g.mul hk (g.neg (g.nat 150))) (g.add (g.mul hf (g.neg (g.nat 180))) (g.mul ha (g.mul ha (g.neg (g.nat 150))))))))) (g.mul ha (g.add (g.mul hr (g.nat 1737)) (g.add (g.mul hk (g.nat 750)) (g.add (g.mul hf (g.neg (g.nat 1345))) (g.mul ha (g.mul ha (g.neg (g.nat 10800)))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 252))) (g.add (g.mul hk (g.neg (g.nat 78))) (g.add (g.mul hf (g.nat 472)) (g.mul ha (g.mul ha (g.neg (g.nat 126)))))))) (g.add (g.mul hf (g.add (g.mul hk (g.neg (g.nat 150))) (g.add (g.mul hf (g.neg (g.nat 436))) (g.mul ha (g.mul ha (g.nat 4830)))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 450))) (g.mul ha (g.mul ha (g.nat 10800)))))))))) (g.mul ha (g.add (g.mul hr (g.add (g.mul hr (g.nat 260)) (g.add (g.mul hk (g.nat 522)) (g.add (g.mul hf (g.neg (g.nat 804))) (g.mul ha (g.mul ha (g.neg (g.nat 3555)))))))) (g.add (g.mul hf (g.add (g.mul hk (g.neg (g.nat 510))) (g.add (g.mul hf (g.nat 288)) (g.mul ha (g.mul ha (g.nat 2907)))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 1350))) (g.mul ha (g.mul ha (g.nat 10125))))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.nat 264)) (g.add (g.mul hc (g.neg (g.nat 210))) (g.mul ha (g.neg (g.nat 2274)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 1228))) (g.mul ha (g.nat 2924)))) (g.add (g.mul hr (g.neg (g.nat 288))) (g.add (g.mul hk (g.neg (g.nat 132))) (g.add (g.mul hf (g.nat 504)) (g.mul ha (g.mul ha (g.nat 9012))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 60)) (g.mul ha (g.nat 5707)))) (g.add (g.mul hr (g.nat 306)) (g.add (g.mul hk (g.neg (g.nat 258))) (g.add (g.mul hf (g.neg (g.nat 1046))) (g.mul ha (g.mul ha (g.neg (g.nat 11616))))))))) (g.mul ha (g.add (g.mul hr (g.nat 966)) (g.add (g.mul hk (g.nat 1302)) (g.add (g.mul hf (g.neg (g.nat 2242))) (g.mul ha (g.mul ha (g.neg (g.nat 18135))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 800)) (g.mul ha (g.neg (g.nat 1110))))) (g.add (g.mul hr (g.nat 286)) (g.add (g.mul hk (g.nat 240)) (g.add (g.mul hf (g.neg (g.nat 394))) (g.mul ha (g.mul ha (g.neg (g.nat 12690))))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 1408))) (g.add (g.mul hk (g.nat 120)) (g.add (g.mul hf (g.nat 4422)) (g.mul ha (g.mul ha (g.nat 19710))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 12)) (g.add (g.mul hk (g.nat 84)) (g.add (g.mul hf (g.neg (g.nat 72))) (g.mul ha (g.mul ha (g.neg (g.nat 2634)))))))) (g.add (g.mul hf (g.add (g.mul hk (g.neg (g.nat 276))) (g.add (g.mul hf (g.neg (g.nat 76))) (g.mul ha (g.mul ha (g.nat 4356)))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 2520))) (g.mul ha (g.mul ha (g.nat 20250))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 250)) (g.mul ha (g.neg (g.nat 1475))))) (g.add (g.mul hr (g.nat 90)) (g.add (g.mul hk (g.nat 150)) (g.add (g.mul hf (g.nat 290)) (g.mul ha (g.mul ha (g.nat 150)))))))) (g.mul ha (g.add (g.mul hr (g.neg (g.nat 669))) (g.add (g.mul hk (g.neg (g.nat 750))) (g.add (g.mul hf (g.nat 1341)) (g.mul ha (g.mul ha (g.nat 10800))))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 84)) (g.add (g.mul hk (g.neg (g.nat 114))) (g.add (g.mul hf (g.neg (g.nat 184))) (g.mul ha (g.mul ha (g.nat 342))))))) (g.add (g.mul hf (g.add (g.mul hk (g.nat 246)) (g.add (g.mul hf (g.nat 236)) (g.mul ha (g.mul ha (g.neg (g.nat 5238))))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.nat 450)) (g.mul ha (g.mul ha (g.neg (g.nat 10800))))))))))) (g.mul ha (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 240))) (g.add (g.mul hk (g.nat 6)) (g.add (g.mul hf (g.nat 600)) (g.mul ha (g.mul ha (g.nat 2565))))))) (g.add (g.mul hf (g.add (g.mul hk (g.nat 366)) (g.add (g.mul hf (g.nat 64)) (g.mul ha (g.mul ha (g.neg (g.nat 4185))))))) (g.mul ha (g.mul ha (g.add (g.mul hk (g.nat 1350)) (g.mul ha (g.mul ha (g.neg (g.nat 10125))))))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hr (g.add (g.mul hc (g.add (g.mul hc (g.nat 50)) (g.mul ha (g.neg (g.nat 145))))) (g.add (g.mul hr (g.nat 120)) (g.add (g.mul hk (g.nat 30)) (g.add (g.mul hf (g.neg (g.nat 240))) (g.mul ha (g.mul ha (g.neg (g.nat 405))))))))) (g.mul hf (g.add (g.mul hc (g.add (g.mul hc (g.nat 50)) (g.mul ha (g.neg (g.nat 145))))) (g.add (g.mul hk (g.nat 30)) (g.add (g.mul hf (g.nat 200)) (g.mul ha (g.mul ha (g.neg (g.nat 405)))))))))) (g.mul ha (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 260))) (g.add (g.mul hk (g.neg (g.nat 60))) (g.add (g.mul hf (g.nat 630)) (g.mul ha (g.mul ha (g.nat 945))))))) (g.mul hf (g.add (g.mul hk (g.neg (g.nat 60))) (g.add (g.mul hf (g.neg (g.nat 510))) (g.mul ha (g.mul ha (g.nat 945)))))))))) (g.add (g.mul hr (g.add (g.mul ha (g.mul ha (g.add (g.mul hr (g.neg (g.nat 300))) (g.add (g.mul hk (g.neg (g.nat 90))) (g.add (g.mul hf (g.nat 270)) (g.mul ha (g.mul ha (g.nat 675)))))))) (g.add (g.mul hr (g.add (g.mul hr (g.nat 60)) (g.mul hf (g.neg (g.nat 156))))) (g.mul hf (g.mul hf (g.nat 124)))))) (g.mul hf (g.add (g.mul ha (g.mul ha (g.add (g.mul hk (g.neg (g.nat 90))) (g.add (g.mul hf (g.neg (g.nat 270))) (g.mul ha (g.mul ha (g.nat 675))))))) (g.mul hf (g.mul hf (g.neg (g.nat 12))))))))))

theorem pairH_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r k f : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) (hk : k ∈ K) (hf : f ∈ K) : pairH a c p n r k f ∈ K :=
  pairH_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) (k₀ := k) (f₀ := f) ha hc hp hn hr hk hf

#print axioms pairH_mem
#print axioms pairH
#print axioms pairH_rel

def pairV (a c p n r k f : E) : E :=
  ((p*((p*((p*(-((336:ℕ):E)))+((n*((504:ℕ):E))+((c*((880:ℕ):E))+(a*(-((1200:ℕ):E)))))))+((n*((n*(-((96:ℕ):E)))+((c*(-((1048:ℕ):E)))+(a*((1408:ℕ):E)))))+((c*((c*(-((656:ℕ):E)))+(a*((1792:ℕ):E))))+((r*((96:ℕ):E))+((k*(-((240:ℕ):E)))+((f*(-((192:ℕ):E)))+(a*(a*(-((912:ℕ):E)))))))))))+((n*((n*((n*(-((72:ℕ):E)))+((c*((288:ℕ):E))+(a*(-((448:ℕ):E))))))+((c*((c*((376:ℕ):E))+(a*(-((1028:ℕ):E)))))+((r*(-((192:ℕ):E)))+((k*((264:ℕ):E))+((f*((240:ℕ):E))+(a*(a*((636:ℕ):E)))))))))+((a*((c*((c*(-((544:ℕ):E)))+(a*((312:ℕ):E))))+((r*((40:ℕ):E))+((k*(-((384:ℕ):E)))+((f*(-((56:ℕ):E)))+(a*(a*((216:ℕ):E))))))))+(c*((k*((96:ℕ):E))+((f*((64:ℕ):E))+(c*(c*((160:ℕ):E)))))))))

theorem pairV_rel {R : E → E → Prop} (g : Closed R)
    {a c p n r k f a₀ c₀ p₀ n₀ r₀ k₀ f₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hn : R n n₀) (hr : R r r₀) (hk : R k k₀) (hf : R f f₀) :
    R (pairV a c p n r k f) (pairV a₀ c₀ p₀ n₀ r₀ k₀ f₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 336))) (g.add (g.mul hn (g.nat 504)) (g.add (g.mul hc (g.nat 880)) (g.mul ha (g.neg (g.nat 1200))))))) (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 96))) (g.add (g.mul hc (g.neg (g.nat 1048))) (g.mul ha (g.nat 1408))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 656))) (g.mul ha (g.nat 1792)))) (g.add (g.mul hr (g.nat 96)) (g.add (g.mul hk (g.neg (g.nat 240))) (g.add (g.mul hf (g.neg (g.nat 192))) (g.mul ha (g.mul ha (g.neg (g.nat 912))))))))))) (g.add (g.mul hn (g.add (g.mul hn (g.add (g.mul hn (g.neg (g.nat 72))) (g.add (g.mul hc (g.nat 288)) (g.mul ha (g.neg (g.nat 448)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 376)) (g.mul ha (g.neg (g.nat 1028))))) (g.add (g.mul hr (g.neg (g.nat 192))) (g.add (g.mul hk (g.nat 264)) (g.add (g.mul hf (g.nat 240)) (g.mul ha (g.mul ha (g.nat 636))))))))) (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 544))) (g.mul ha (g.nat 312)))) (g.add (g.mul hr (g.nat 40)) (g.add (g.mul hk (g.neg (g.nat 384))) (g.add (g.mul hf (g.neg (g.nat 56))) (g.mul ha (g.mul ha (g.nat 216)))))))) (g.mul hc (g.add (g.mul hk (g.nat 96)) (g.add (g.mul hf (g.nat 64)) (g.mul hc (g.mul hc (g.nat 160)))))))))

theorem pairV_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p n r k f : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hn : n ∈ K) (hr : r ∈ K) (hk : k ∈ K) (hf : f ∈ K) : pairV a c p n r k f ∈ K :=
  pairV_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (n₀ := n) (r₀ := r) (k₀ := k) (f₀ := f) ha hc hp hn hr hk hf

#print axioms pairV_mem
#print axioms pairV
#print axioms pairV_rel

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Elimination for the proportional pair. Every specialization used below
has its own nonzero pivot. The exceptional subcases are algebraic identities
in arbitrary characteristic-zero fields. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {E : Type} [Field E] [Algebra ℚ E]

def fullSupport (a c p n r k f t d e : E) : Prop :=
  ∀ x : Fin 8 → E,
    let K := IntermediateField.adjoin ℚ (range x)
    a∈K → c∈K → p∈K → n∈K → r∈K → k∈K → f∈K → t∈K → d∈K → e∈K →
    AlgebraicIndependent ℚ x

theorem input_mem (x : Fin 8 → E) (i : Fin 8) :
    x i ∈ IntermediateField.adjoin ℚ (range x) := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩

variable [CharZero E]

omit [Algebra ℚ E] [CharZero E] in
theorem pairL_decompose (a c p n : E) :
    pairL a c p n = 9*c + (-51*a+36*n+ -30*p) := by
  unfold pairL
  norm_num
  ring

/-- If L and Z both vanish, solve for c, f. At the all-ones sample
the remaining equation 2I evaluates to 736. -/
theorem pair_both_zero (a c p n r k f t d e : E)
    (F : fullSupport a c p n r k f t d e)
    (hI : -8*a*f+(2*pairL a c p n*k+pairI a c p n r)=0)
    (hZ : 4*f+pairZ a c p n r=0) (hL : pairL a c p n=0) : False := by
  let x : Fin 8 → E := ![a,p,n,r,k,t,d,e]
  let K := IntermediateField.adjoin ℚ (range x)
  have ha : a∈K := input_mem x 0
  have hp : p∈K := input_mem x 1
  have hn : n∈K := input_mem x 2
  have hr : r∈K := input_mem x 3
  have hk : k∈K := input_mem x 4
  have ht : t∈K := input_mem x 5
  have hd : d∈K := input_mem x 6
  have he : e∈K := input_mem x 7
  have hL' := (pairL_decompose a c p n).symm.trans hL
  have hc : c∈K := by
    have h : -51*a+36*n+ -30*p∈K := by
      repeat' first | assumption | apply K.add_mem | apply K.neg_mem | apply K.mul_mem | exact K.natCast_mem _
    exact QuarterRank.affine_mem K (K.natCast_mem 9) h (by norm_num) hL'
  have hf := QuarterRank.affine_mem K (K.natCast_mem 4)
    (pairZ_mem K ha hc hp hn hr) (by norm_num) hZ
  have hX := F x ha hc hp hn hr hk hf ht hd he
  let g := closed_sample x
  have sa : sample x a 1 := sample_input x 0
  have sp : sample x p 1 := sample_input x 1
  have sn : sample x n 1 := sample_input x 2
  have sr : sample x r 1 := sample_input x 3
  have sk : sample x k 1 := sample_input x 4
  have sc : sample x c 5 := g.pivot (g.nat 9)
    (g.add (g.add (g.mul (g.neg (g.nat 51)) sa) (g.mul (g.nat 36) sn))
      (g.mul (g.neg (g.nat 30)) sp)) (by norm_num) (by norm_num) hL' (by norm_num)
  have sf : sample x f 23 := g.pivot (g.nat 4) (pairZ_rel g sa sc sp sn sr)
    (by norm_num) (by norm_num) hZ (by norm_num [pairZ])
  have h := sample_zero x hX (g.add (g.mul (g.mul (g.neg (g.nat 8)) sa) sf)
    (g.add (g.mul (g.mul (g.nat 2) (pairL_rel g sa sc sp sn)) sk) (pairI_rel g sa sc sp sn sr))) hI
  norm_num [pairL,pairI] at h

/-- Z vanishes but L does not. Solve for f,k, then 8J specializes to 30568. -/
theorem pair_Z_zero (a c p n r k f t d e : E)
    (F : fullSupport a c p n r k f t d e)
    (hI : -8*a*f+(2*pairL a c p n*k+pairI a c p n r)=0)
    (hZ : 4*f+pairZ a c p n r=0) (hL : pairL a c p n ≠ 0)
    (hJ : pairJ a c p n r k f = 0) : False := by
  let x : Fin 8 → E := ![a,c,p,n,r,t,d,e]
  let K := IntermediateField.adjoin ℚ (range x)
  have ha : a∈K := input_mem x 0
  have hc : c∈K := input_mem x 1
  have hp : p∈K := input_mem x 2
  have hn : n∈K := input_mem x 3
  have hr : r∈K := input_mem x 4
  have ht : t∈K := input_mem x 5
  have hd : d∈K := input_mem x 6
  have he : e∈K := input_mem x 7
  have hf := QuarterRank.affine_mem K (K.natCast_mem 4)
    (pairZ_mem K ha hc hp hn hr) (by norm_num) hZ
  have hI' : 2*pairL a c p n*k+(-8*a*f+pairI a c p n r)=0 := by linear_combination hI
  have hk := QuarterRank.affine_mem K
    (K.mul_mem (K.natCast_mem 2) (pairL_mem K ha hc hp hn))
    (K.add_mem (K.mul_mem (K.mul_mem (K.neg_mem (K.natCast_mem 8)) ha) hf)
      (pairI_mem K ha hc hp hn hr)) (mul_ne_zero (by norm_num) hL) hI'
  have hX := F x ha hc hp hn hr hk hf ht hd he
  let g := closed_sample x
  have sa : sample x a 1 := sample_input x 0
  have sc : sample x c 1 := sample_input x 1
  have sp : sample x p 1 := sample_input x 2
  have sn : sample x n 1 := sample_input x 3
  have sr : sample x r 1 := sample_input x 4
  have sf : sample x f 18 := g.pivot (g.nat 4) (pairZ_rel g sa sc sp sn sr)
    (by norm_num) (by norm_num) hZ (by norm_num [pairZ])
  have sk : sample x k (-2/3) := g.pivot (g.mul (g.nat 2) (pairL_rel g sa sc sp sn))
    (g.add (g.mul (g.mul (g.neg (g.nat 8)) sa) sf) (pairI_rel g sa sc sp sn sr))
    (mul_ne_zero (by norm_num) hL) (by norm_num [pairL]) hI' (by norm_num [pairL,pairI])
  have h := sample_zero x hX (pairJ_rel g sa sc sp sn sr sk sf) hJ
  norm_num [pairJ] at h

/-- Nonzero a and Z permit the two pivots f,t. The specialized value of
8H is 216 at a=c=p=n=r=k=1, f=3, t=171/10. -/
theorem pair_regular (a c p n r k f t d e : E)
    (F : fullSupport a c p n r k f t d e)
    (hI : -8*a*f+(2*pairL a c p n*k+pairI a c p n r)=0)
    (hJ : 8*(4*f+pairZ a c p n r)*t+pairJ a c p n r k f=0)
    (hH : pairV a c p n r k f*t+pairH a c p n r k f=0)
    (hZ : 4*f+pairZ a c p n r ≠ 0) (ha' : a ≠ 0) : False := by
  let x : Fin 8 → E := ![a,c,p,n,r,k,d,e]
  let K := IntermediateField.adjoin ℚ (range x)
  have ha : a∈K := input_mem x 0
  have hc : c∈K := input_mem x 1
  have hp : p∈K := input_mem x 2
  have hn : n∈K := input_mem x 3
  have hr : r∈K := input_mem x 4
  have hk : k∈K := input_mem x 5
  have hd : d∈K := input_mem x 6
  have he : e∈K := input_mem x 7
  have hf := QuarterRank.affine_mem K (K.mul_mem (K.neg_mem (K.natCast_mem 8)) ha)
    (K.add_mem (K.mul_mem (K.mul_mem (K.natCast_mem 2) (pairL_mem K ha hc hp hn)) hk)
      (pairI_mem K ha hc hp hn hr)) (mul_ne_zero (by norm_num) ha') hI
  have ht := QuarterRank.affine_mem K (K.mul_mem (K.natCast_mem 8)
    (K.add_mem (K.mul_mem (K.natCast_mem 4) hf) (pairZ_mem K ha hc hp hn hr)))
    (pairJ_mem K ha hc hp hn hr hk hf) (mul_ne_zero (by norm_num) hZ) hJ
  have hX := F x ha hc hp hn hr hk hf ht hd he
  let g := closed_sample x
  have sa : sample x a 1 := sample_input x 0
  have sc : sample x c 1 := sample_input x 1
  have sp : sample x p 1 := sample_input x 2
  have sn : sample x n 1 := sample_input x 3
  have sr : sample x r 1 := sample_input x 4
  have sk : sample x k 1 := sample_input x 5
  have sf : sample x f 3 := g.pivot (g.mul (g.neg (g.nat 8)) sa)
    (g.add (g.mul (g.mul (g.nat 2) (pairL_rel g sa sc sp sn)) sk) (pairI_rel g sa sc sp sn sr))
    (mul_ne_zero (by norm_num) ha') (by norm_num) hI (by norm_num [pairL,pairI])
  have st : sample x t (171/10) := g.pivot
    (g.mul (g.nat 8) (g.add (g.mul (g.nat 4) sf) (pairZ_rel g sa sc sp sn sr)))
    (pairJ_rel g sa sc sp sn sr sk sf) (mul_ne_zero (by norm_num) hZ)
    (by norm_num [pairZ]) hJ (by norm_num [pairZ,pairJ])
  have h := sample_zero x hX
    (g.add (g.mul (pairV_rel g sa sc sp sn sr sk sf) st) (pairH_rel g sa sc sp sn sr sk sf)) hH
  norm_num [pairV,pairH] at h

/-- With a=0 and Z nonzero, there are only seven parameters. One of k,c
is recovered before the pivot for t. -/
theorem pair_a_zero (c p n r k f t d e : E)
    (F : fullSupport 0 c p n r k f t d e)
    (hI : -8*0*f+(2*pairL 0 c p n*k+pairI 0 c p n r)=0)
    (hJ : 8*(4*f+pairZ 0 c p n r)*t+pairJ 0 c p n r k f=0)
    (hZ : 4*f+pairZ 0 c p n r ≠ 0) : False := by
  classical
  let x : Fin 8 → E := ![if pairL 0 c p n=0 then k else c,p,n,r,f,d,e,e]
  let K := IntermediateField.adjoin ℚ (range x)
  have ha : (0:E)∈K := K.zero_mem
  have hu : (if pairL 0 c p n=0 then k else c)∈K := input_mem x 0
  have hp : p∈K := input_mem x 1
  have hn : n∈K := input_mem x 2
  have hr : r∈K := input_mem x 3
  have hf : f∈K := input_mem x 4
  have hd : d∈K := input_mem x 5
  have he : e∈K := input_mem x 6
  have hck : c∈K ∧ k∈K := by
    by_cases h : pairL 0 c p n=0
    · rw [ite_eq_left h] at hu
      have h' : -51*0+36*n+ -30*p∈K := by
        repeat' first | assumption | apply K.add_mem | apply K.neg_mem | apply K.mul_mem | exact K.natCast_mem _
      exact ⟨QuarterRank.affine_mem K (K.natCast_mem 9) h' (by norm_num)
        ((pairL_decompose 0 c p n).symm.trans h),hu⟩
    rw [ite_eq_right h] at hu
    exact ⟨hu,QuarterRank.affine_mem K
      (K.mul_mem (K.natCast_mem 2) (pairL_mem K ha hu hp hn))
      (pairI_mem K ha hu hp hn hr) (mul_ne_zero (by norm_num) h)
      (by linear_combination hI)⟩
  obtain ⟨hc,hk⟩ := hck
  have ht := QuarterRank.affine_mem K (K.mul_mem (K.natCast_mem 8)
    (K.add_mem (K.mul_mem (K.natCast_mem 4) hf) (pairZ_mem K ha hc hp hn hr)))
    (pairJ_mem K ha hc hp hn hr hk hf) (mul_ne_zero (by norm_num) hZ) hJ
  have hx := F x ha hc hp hn hr hk hf ht hd he
  exact (by decide : (6:Fin 8) ≠ 7) (hx.injective (show x 6 = x 7 from rfl))

theorem pair_excluded (a c p n r k f t d e : E)
    (F : fullSupport a c p n r k f t d e)
    (hI : -8*a*f+(2*pairL a c p n*k+pairI a c p n r)=0)
    (hJ : 8*(4*f+pairZ a c p n r)*t+pairJ a c p n r k f=0)
    (hH : pairV a c p n r k f*t+pairH a c p n r k f=0) : False := by
  by_cases hZ : 4*f+pairZ a c p n r=0
  · by_cases hL : pairL a c p n = 0
    · exact pair_both_zero a c p n r k f t d e F hI hZ hL
    rw [hZ,mul_zero,zero_mul,zero_add] at hJ
    exact pair_Z_zero a c p n r k f t d e F hI hZ hL hJ
  by_cases ha : a=0
  · subst a
    exact pair_a_zero c p n r k f t d e F hI hJ hZ
  exact pair_regular a c p n r k f t d e F hI hJ hH hZ ha

#print axioms fullSupport
#print axioms input_mem
#print axioms pairL_decompose
#print axioms pair_both_zero
#print axioms pair_Z_zero
#print axioms pair_regular
#print axioms pair_a_zero
#print axioms pair_excluded
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
