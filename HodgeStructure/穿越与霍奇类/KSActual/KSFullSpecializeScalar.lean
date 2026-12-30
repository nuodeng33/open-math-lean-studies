import KSFullSpecializeHolomorphic

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable (p : V) (b : Bool)

theorem singleCriterion {x : V → Period → Box ℂ} (h : regular x)
    (w : ∀ᶠ z in 𝓝 0, ∀ j, D (KSBlock.residual (z+p) b j) (x z j)=0) :
    (∃ y, regular y ∧ ∀ᶠ z in 𝓝 0, ∀ j,
      D (KSBlock.residual (z+p) b j) (y z j)=x z j) ↔
    ∀ᶠ z in 𝓝 0, ∀ j ∈ labels (z+p) b, x z j 3=0 := by
  obtain ⟨u,rfl⟩ := asVector h
  have t := (one p b u 0).mpr w
  have k := (KSActive.singleExact p b).1 (fun i => germs Period (u i)) t
  have a := KSActive.vanishesIff (fun z => labels z b) p (u 3).property
  rw [←show KSActive.vanishes (fun z => labels z b) p (germs Period (u 3)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j ∈ labels (z+p) b, vector u z j 3=0 from a]
  rw [←k]
  constructor
  · rintro ⟨y,d,q⟩
    obtain ⟨v,rfl⟩ := asVector d
    exact ⟨_,(one p b v u).mpr q⟩
  rintro ⟨y,q⟩
  choose v e using fun i => lift (y i)
  exact ⟨_,vectorGood v,(one p b v u).mp (by simpa only [e] using q)⟩

theorem pairCriterion {x : V → Γ → Both ℂ} (h : regular x)
    (w : ∀ᶠ z in 𝓝 0, ∀ j, KSDeflate.doublePlain (z+p) j (x z j)=0) :
    (∃ y, regular y ∧ ∀ᶠ z in 𝓝 0, ∀ j,
      KSDeflate.doublePlain (z+p) j (y z j)=x z j) ↔
    ∀ᶠ z in 𝓝 0, ∀ j ∈ both (z+p), x z j 3 3=0 := by
  obtain ⟨u,rfl⟩ := asArray h
  have t := (two p u 0).mpr w
  have k := (KSActive.pairedExact p).1 (fun i l => germs Γ (u i l)) t
  have a := KSActive.vanishesIff both p (u 3 3).property
  rw [←show KSActive.vanishes both p (germs Γ (u 3 3)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j ∈ both (z+p), array u z j 3 3=0 from a]
  rw [←k]
  constructor
  · rintro ⟨y,d,q⟩
    obtain ⟨v,rfl⟩ := asArray d
    exact ⟨_,(two p v u).mpr q⟩
  rintro ⟨y,q⟩
  choose v e using fun i l => lift (y i l)
  exact ⟨_,arrayGood v,(two p v u).mp (by simpa only [e] using q)⟩

end
end KSSpecialize