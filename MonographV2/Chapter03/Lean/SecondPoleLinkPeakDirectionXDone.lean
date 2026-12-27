import SecondPoleLinkPeakDirectionXPair
import SecondPoleLinkPeakDirectionAxisR
import SecondPoleLinkPeakDirectionAxisS

/- Both weighted possibilities at x=b=1 in the 0300b chart. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_iff hasPole)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}

theorem Chart.no_0300b [IsAlgClosed K] [CharP (ResidueField V.valuationSubring) 31]
    (p : Chart V A L z 0 (some 1) 1)
    (hu : hasPole V (z 4)=false) (hc : hasPole V (z 6)=false)
    (hd : picture V z 0=0) (ht : picture V z 3=0) (hz : picture V z 6=0) : False := by
  obtain ⟨_,h⟩ := p.pair_0300b hu hc hd ht hz
  have b (i : Fin 11) : V (z i)≤1 := by
    by_cases e : i=4
    · subst i; simpa [hasPole] using hu
    by_cases r : i=6
    · subst i; simpa [hasPole] using hc
    exact p.bound i e r
  have matchAll (i : Fin 11) : picture V z i=ground V (z i) := by
    by_cases e : i=4
    · subst i;simp [picture_u,hu]
    by_cases r : i=6
    · subst i;simp [picture_c,hc]
    exact picture_at z i e r
  simp only [matchAll] at h hd ht hz
  have d := (ground_iff V (b 0)).mp hd
  have t := (ground_iff V (b 3)).mp ht
  have c := (ground_iff V (b 6)).mp hz
  have w : V (z 7)<1 := p.od.prior 0 (by decide)
  have l : V L<1 := p.tp.1
  have a : A=1 := p.md.one
  have x : z 1=1 := p.tp.2.one
  have q : z 8=1 := p.od.one
  have pa : ground V A=1 := by rw [a,ground_one]
  have px : ground V (z 1)=1 := by rw [x,ground_one]
  have pb : ground V (z 8)=1 := by rw [q,ground_one]
  let y := packed A L z
  have bound (i : Fin 13) : V (y i)≤1 := by
    fin_cases i
    · exact p.midBound 0
    · exact l.le
    · exact b 0
    · exact b 1
    · exact b 2
    · exact b 3
    · exact b 4
    · exact b 5
    · exact b 6
    · exact b 7
    · exact b 8
    · exact b 9
    · exact b 10
  have rows (j : Fin 11) (_ : 4 ≤ j.val) : readPoly y (powers j)=0 :=
    (packed_eq A L z j).trans (p.eq j)
  rcases h with ⟨f,g,s,r⟩|⟨f,g,s,r⟩
  · have sm := (ground_iff V (b 5)).mp s
    have small (i : Fin 13) (e : 0<weightR i) : V (y i)<1 := by
      fin_cases i
      · exact absurd e (by decide)
      · exact l
      · exact d
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · exact t
      · exact absurd e (by decide)
      · exact sm
      · exact c
      · exact w
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · exact absurd e (by decide)
    obtain ⟨u⟩ := scale_positive V weightR y bound small ⟨1,by decide,p.l0⟩
    exact closeR u pa px f pb g r rows
  have rm := (ground_iff V (b 10)).mp r
  have small (i : Fin 13) (e : 0<weightS i) : V (y i)<1 := by
    fin_cases i
    · exact absurd e (by decide)
    · exact l
    · exact d
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact t
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact c
    · exact w
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact rm
  obtain ⟨u⟩ := scale_positive V weightS y bound small ⟨1,by decide,p.l0⟩
  exact closeS u pa px f s pb g rows

#print axioms Chart.no_0300b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
