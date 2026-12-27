import SixthBranchSides
import SixthBranchResolved

/-! Both support bounds and the two border tests are consequences of
two finite jet calculations through orders four and eight. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MvPolynomial Chart RatJet RatJet.Sixth RatJet.Sixth.Solution MultiplicationBudget
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000
variable {K : Type} [Field K]

def offset (a b : K) : Plane K →+* Plane K := eval₂Hom C (shift (C a) (C b) X 1)

theorem translated_jet (p : Block K) (a b : K) (i : Fin 11) :
    jet (translated p a b i) firstWeight 1 =
      (jet (p i) firstWeight 1).map (offset a b) := by
  let r : K →+* Polynomial (Plane K) := Polynomial.C.comp C
  let x : Column (Polynomial (Plane K)) := raised firstWeight (Polynomial.X : Polynomial (Plane K))
    (Polynomial.C ∘ (X : Column (Plane K)))
  let u := eval₂Hom r (fill x Polynomial.X)
  let g := Polynomial.mapRingHom (offset a b)
  have c : u.comp C = g.comp r := by
    apply RingHom.ext
    intro t
    simp [u,g,r,offset]
  have z : u (X 11)=Polynomial.X := (eval₂Hom_X' _ _ _).trans rfl
  have z' : g Polynomial.X=Polynomial.X := Polynomial.map_X (offset a b)
  have e (j : Fin 11) : u (X j.castSucc)=x j := by
    unfold u
    rw [eval₂Hom_X',fill,Fin.lastCases_castSucc]
  have eq : u ∘ shift (C a) (C b) (X ∘ Fin.castSucc) (X 11)=g ∘ x := by
    funext j
    have jmap : g (x j)=Polynomial.X^(firstWeight j)*Polynomial.C (shift (C a) (C b) X 1 j) := by
      simp [x,raised,g,offset]
    have uc (v : K) : u (C v)=Polynomial.C (C v) := eval₂Hom_C _ _ _
    simp only [Function.comp_apply,jmap,shift]
    by_cases h : j=0
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,map_add,map_mul,uc,z,e,mul_one,map_add]
      dsimp only [x,raised,Function.comp_apply]
      rw [show firstWeight 0=1 from rfl,pow_one]
      ring
    by_cases h' : j=6
    · subst j
      rw [ite_eq_right h,ite_eq_right h,ite_eq_left rfl,ite_eq_left rfl,map_add,map_mul,uc,z,e,mul_one,map_add]
      dsimp only [x,raised,Function.comp_apply]
      rw [show firstWeight 6=1 from rfl,pow_one]
      ring
    · simp only [ite_eq_right h,ite_eq_right h',e]
      rfl
  simp only [jet,map_one,one_mul]
  change u (atPoint p C (shift (C a) (C b) (X ∘ Fin.castSucc) (X 11)) (X 11) i)=
    g (atPoint p r x Polynomial.X i)
  rw [atPoint_map,atPoint_map,c,z,z',eq]

theorem below_translation {p : Block K} {k : Column ℕ} (l : below p firstWeight k)
    (a b : K) : below (translated p a b) firstWeight k := by
  intro i n hn
  rw [translated_jet,Polynomial.coeff_map,l i n hn,map_zero]

variable [CharZero K]

def truncated (p : Block K) (w k : Column ℕ) (b : ℕ → K) (d : Data) :=
  ∀ i n, n ≤ k i → (jet (p i) w 1).coeff n = if n=k i then initial b (d.row i) else 0

namespace truncated
variable {p : Block K} {w k : Column ℕ} {b : ℕ → K} {d : Data}
    (a : truncated p w k b d)
include a

theorem low : below p w k := by
  intro i n h
  rw [a i n h.le,ite_eq_right h.ne]

theorem exact_initial (i : Fin 11) :
    (jet (p i) w 1).coeff (k i)=initial b (d.row i) := by rw [a i _ le_rfl,ite_eq_left rfl]

theorem starts : Starts (transform p w k) d b := fun i =>
  (first_jet (lower_of_below a.low) i).trans (a.exact_initial i)

end truncated

structure InitialJets (m : AffineB.Labels K) (b : ℕ → K) : Prop where
  first : truncated (Source.polynomial m) firstWeight order b First.table
  deep : truncated (shiftedSource m) secondWeight deepOrder b Deep.table

namespace InitialJets
variable {m : AffineB.Labels K} {b : ℕ → K} (h : InitialJets m b)

theorem checks (h : InitialJets m b) : Checks m b := by
  have a := lower_of_below h.first.low
  have u : lower (shiftedSource m) firstWeight order :=
    lower_of_below (below_translation h.first.low (3*m 30/8) (m 30/16))
  exact ⟨a,u,lower_of_below h.deep.low,h.first.starts,h.deep.starts,
    outer_face a h.first.exact_initial,middle_face u h.deep.exact_initial⟩

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed K] [IsAlgClosed E]

include h in
theorem degree (hb : AlgebraicIndependent ℚ (b ∘ pos)) {v : K} (hv : v≠0)
    {ι : K⟦X⟧ →+* E} (hi : Function.Injective ι)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z) ≤ 1)
    (tiny : V.valuation (ι PowerSeries.X)<1) (y : AffineB.Labels E)
    (label : m 30=b 10)
    (images : (ι.comp PowerSeries.C) ∘ m=Source.ratios y (y 29))
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y)
    (h29 : y 29=ι (PowerSeries.X^15)*ι (PowerSeries.C v)) :
    Nat.card (OrderedCenter V.valuation (y 29) F hf y hy he)=12 := by
  rw [h29] at images
  exact (h.checks.count hb hv hi V integral tiny y label images F hf hy he h29).2

#print axioms translated_jet
#print axioms below_translation
#print axioms checks
#print axioms degree
end InitialJets
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
