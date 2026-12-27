import FirstPoleFreeSlot
import FirstPoleFreeBasic

/-! All ten coefficients of the two upper eliminations belong to the original valuation ring. The proof evaluates the same integer polynomials inside the subring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
structure Coefficients (A : ValuationSubring K) (V W L : K[X]) : Prop where
  okn23 : A.valuation (n23 (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2))≤1
  okn25 : A.valuation (n25 (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (L.coeff 6) (W.coeff 0) (W.coeff 2) (W.coeff 1))≤1
  oknH : A.valuation (nH (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2) (W.coeff 1))≤1
  oknY : A.valuation (nY (V.coeff 5) (V.coeff 4) (V.coeff 2) (L.coeff 6) (L.coeff 5) (L.coeff 4) (W.coeff 0) (L.coeff 2) (W.coeff 2) (W.coeff 1))≤1
  oknB : A.valuation (nB (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2))≤1
  oknL : A.valuation (nL (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2) (W.coeff 1))≤1
  okjY : A.valuation (jY (V.coeff 5) (V.coeff 4) (V.coeff 2) (L.coeff 6) (W.coeff 2) (W.coeff 1))≤1
  okvB : A.valuation (vB (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2))≤1
  okvL : A.valuation (vL (V.coeff 6) (V.coeff 4) (W.coeff 0) (W.coeff 2))≤1
  okvH : A.valuation (vH (V.coeff 6) (W.coeff 2))≤1

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem coefficients : Coefficients A V W L := by
  have bounded (x : A) : A.valuation (A.subtype x)≤1 := (A.valuation_le_one_iff _).mpr x.property
  let sA : A := ⟨V.coeff 6,(A.valuation_le_one_iff _).mp (h.good.v0 6).1⟩
  let sB : A := ⟨V.coeff 5,(A.valuation_le_one_iff _).mp (h.good.v0 5).1⟩
  let sC : A := ⟨V.coeff 4,(A.valuation_le_one_iff _).mp (h.good.v0 4).1⟩
  let sD : A := ⟨V.coeff 2,(A.valuation_le_one_iff _).mp (h.good.v0 2).1⟩
  let sE : A := ⟨V.coeff 0,(A.valuation_le_one_iff _).mp (h.good.v0 0).1⟩
  let sk : A := ⟨W.coeff 2,(A.valuation_le_one_iff _).mp (h.good.w 2).1⟩
  let sl : A := ⟨W.coeff 1,(A.valuation_le_one_iff _).mp (h.good.w 1).1⟩
  let sM : A := ⟨W.coeff 0,(A.valuation_le_one_iff _).mp (h.good.w 0).1⟩
  let sF : A := ⟨L.coeff 6,(A.valuation_le_one_iff _).mp (h.good.l 6).1⟩
  let sG : A := ⟨L.coeff 5,(A.valuation_le_one_iff _).mp (h.good.l 5).1⟩
  let sI : A := ⟨L.coeff 4,(A.valuation_le_one_iff _).mp (h.good.l 4).1⟩
  let sU : A := ⟨L.coeff 2,(A.valuation_le_one_iff _).mp (h.good.l 2).1⟩
  constructor
  · have eq := bounded (n23 sA sC sM sk)
    simp only [n23,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (n25 sA sB sC sD sF sM sk sl)
    simp only [n25,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (nH sA sB sC sD sE sF sI sM sk sl)
    simp only [nH,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (nY sB sC sD sF sG sI sM sU sk sl)
    simp only [nY,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (nB sA sB sC sD sE sF sI sM sk)
    simp only [nB,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (nL sA sB sC sD sE sF sI sM sk sl)
    simp only [nL,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (jY sB sC sD sF sk sl)
    simp only [jY,map_add,map_sub,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (vB sA sC sM sk)
    simp only [vB,map_add,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (vL sA sC sM sk)
    simp only [vL,map_add,map_sub,map_mul,map_pow,map_ofNat] at eq
    exact eq
  · have eq := bounded (vH sA sk)
    simp only [vH,map_add,map_mul,map_ofNat] at eq
    exact eq

#print axioms coefficients
end


section
variable {A : ValuationSubring K} {V W L Y : K[X]} {ω : K}

theorem Controlled.cancel {x a b m : K} (p : Controlled A a b (m*x))
    (v : A.valuation m=1) : Controlled A a b x := by
  have n := A.valuation.ne_zero_iff.mp (v.trans_ne one_ne_zero)
  have i : A.valuation m⁻¹≤1 := by rw [map_inv₀,v,inv_one]
  have e := p.times i
  rw [←mul_assoc,inv_mul_cancel₀ n,one_mul] at e
  exact e

variable (ok : Coefficients A V W L)
variable (yr : ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω))
include ok yr in
theorem channel_error (a : A.valuation (V.coeff 6)≤1)
    (k : A.valuation (W.coeff 2)≤1) : UpperError A ω V W (yChannel Y V W L/ω) := by
  have e : A.valuation (2*V.coeff 6+W.coeff 2)≤1 :=
    A.valuation.map_add_le (reads.of_le a).twice.1 k
  unfold UpperError at yr ⊢
  have q := ((yr 19 (by decide)).sub ((yr 21 (by decide)).times e)).sub
    ((yr 23 (by decide)).times ok.okn23)
  have u := ((yr 25 (by decide)).times ok.okn25).nat_mul 256
  have v := (q.nat_mul 768).add u
  unfold yChannel
  convert v using 1
  ring

#print axioms channel_error
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

variable [CharZero K] [CharZero (ResidueField A)]
theorem entries_controlled {Y : K[X]}
    (yr : ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω))
    (y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1) :
    UpperError A ω V W (kCol V W*(V.coeff 5/ω)) ∧
    UpperError A ω V W (kCol V W*(W.coeff 1/ω)) := by
  have k := ((reads.even (i:=6) h.good.v0 (by decide)).sub
    (reads.even (i:=2) h.good.w (by decide)).twice).1
  exact odd_split k y (yr 29 (by decide))

theorem high_error {Y : K[X]}
    (yr : ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω))
    (y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1) :
    UpperError A ω V W (highRemainder V W L/ω) := by
  have ok := coefficients h
  obtain ⟨b,l⟩ := entries_controlled h yr y
  have e := yr 29 (by decide)
  unfold UpperError at b l e ⊢
  have a := Controlled.left A (adjustedH V W/ω) (kCol V W*(lambdaCol V W/ω))
  have hh : A.valuation (adjustedH V W)≤1 := by
    rw [←div_mul_cancel₀ (adjustedH V W) h.ne]
    exact Six.times_bounded A.valuation h.h_read.1 h.small.le
  have mul : A.valuation (nH (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2) (V.coeff 0) (L.coeff 6) (L.coeff 4) (W.coeff 0) (W.coeff 2) (W.coeff 1)+
      3*adjustedH V W*(V.coeff 5+2*W.coeff 1))≤1 := by
    exact A.valuation.map_add_le ok.oknH (Six.times_bounded A.valuation
      (triple (reads.of_le hh)).1 (A.valuation.map_add_le (h.good.v0 5).1
        (reads.of_le (h.good.w 1).1).twice.1))
  have t := ((a.mul mul).nat_mul 768).add (e.mul ok.oknY)
  have p := t.add (((b.mul ok.oknB).add (l.mul ok.oknL)).nat_mul 768)
  unfold highRemainder
  rw [y] at p
  convert p using 1
  ring

#print axioms entries_controlled
#print axioms high_error
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
