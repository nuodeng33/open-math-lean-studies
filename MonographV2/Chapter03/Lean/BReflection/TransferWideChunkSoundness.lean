module
public import BReflection.TransferWideChunk
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide

theorem checkFinalTargets_zero {A : Type*} [CommRing A] {p : ℕ} (hp : (p : A) = 0)
    (n uFuel mFuel : ℕ) (x : ℕ → A) (finalNodes : List (List (ℕ × ℕ)))
    (hfin : ∀ P ∈ finalNodes, evalSPoly n x P = 0)
    (targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hcert : checkFinalTargets p n uFuel mFuel finalNodes targets = true) :
    ∀ tc ∈ targets, evalSPoly n x tc.1 = 0 := by
  induction targets with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨tgt, comb⟩
    dsimp only [checkFinalTargets] at hcert
    cases hc : spolyCombMod p n uFuel mFuel finalNodes comb with
    | none => simp [hc] at hcert
    | some out =>
      simp only [hc, Bool.and_eq_true] at hcert
      intro tc htc
      rw [List.mem_cons] at htc
      rcases htc with rfl | htl
      · rw [← eq_of_beq hcert.1]
        exact evalSPoly_combMod_zero hp n uFuel mFuel x finalNodes hfin comb out hc
      · exact ih hcert.2 tc htl

def SegmentZeroSound (p n uFuel : ℕ) (origRaws : List ℕ) (finalNodes : List (List (ℕ × ℕ))) : Prop :=
  ∀ {A : Type} [CommRing A], (p : A) = 0 → ∀ x : ℕ → A,
    (∀ raw ∈ origRaws, evalSPoly n x (unpackSPoly uFuel raw) = 0) →
    ∀ P ∈ finalNodes, evalSPoly n x P = 0

theorem segmented_init (p n uFuel : ℕ) (origRaws : List ℕ) :
    SegmentZeroSound p n uFuel origRaws (origRaws.map (unpackSPoly uFuel)) := by
  intro A _ _ x horig P hP
  rw [List.mem_map] at hP
  obtain ⟨raw, hraw, rfl⟩ := hP
  exact horig raw hraw

theorem segmented_step (p n uFuel mFuel : ℕ) (origRaws : List ℕ)
    (nodes finalNodes : List (List (ℕ × ℕ))) (steps : List (ℕ × List (ℕ × ℕ)))
    (hzero : SegmentZeroSound p n uFuel origRaws nodes)
    (hcheck : runDAGSteps p n uFuel mFuel nodes steps = some finalNodes) :
    SegmentZeroSound p n uFuel origRaws finalNodes := by
  intro A _ hp x horig
  exact runDAGSteps_zero hp n uFuel mFuel x steps nodes finalNodes (hzero hp x horig) hcheck

theorem segmented_vars_mem_ideal (p n uFuel mFuel : ℕ) [NeZero p]
    (origRaws : List ℕ) (finalNodes : List (List (ℕ × ℕ)))
    (targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hzero : SegmentZeroSound p n uFuel origRaws finalNodes)
    (hcert : checkFinalTargets p n uFuel mFuel finalNodes targets = true) :
    ∀ tc ∈ targets, spolyToMvPoly p n tc.1 ∈
      Ideal.span {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)} := by
  let S : Set (MvPolynomial (Fin n) (ZMod p)) :=
    {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)}
  let I : Ideal (MvPolynomial (Fin n) (ZMod p)) := Ideal.span S
  let Q := MvPolynomial (Fin n) (ZMod p) ⧸ I
  let xQ : ℕ → Q := fun i =>
    if hi : i < n then Ideal.Quotient.mk I (MvPolynomial.X ⟨i, hi⟩) else 0
  have hpQ : (p : Q) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) Q), ZMod.natCast_self, map_zero]
  have hxQ : (fun i : Fin n => xQ i.val) =
      fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i) := by
    funext i; simp [xQ, i.isLt]
  have haev : MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ (ZMod p) I := by
    ext i; simp
  have horigQ : ∀ raw ∈ origRaws, evalSPoly n xQ (unpackSPoly uFuel raw) = 0 := by
    intro raw hraw
    rw [← aeval_spolyToMvPoly (p := p) n xQ, hxQ, haev]
    change Ideal.Quotient.mk I (spolyToMvPoly p n (unpackSPoly uFuel raw)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨raw, hraw, rfl⟩
  have htgt := checkFinalTargets_zero hpQ n uFuel mFuel xQ finalNodes (hzero hpQ xQ horigQ) targets hcert
  intro tc htc
  have h0 := htgt tc htc
  rw [← aeval_spolyToMvPoly (p := p) n xQ, hxQ, haev] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

lemma mkeyToMvPolyAux_zero (p n : ℕ) : ∀ k idx, mkeyToMvPolyAux p n k idx 0 = 1 := by
  intro k
  induction k with
  | zero => intro idx; rfl
  | succ k ih => intro idx; simp [mkeyToMvPolyAux, ih]

theorem segmented_one_mem_ideal (p n uFuel mFuel : ℕ) [NeZero p]
    (origRaws : List ℕ) (finalNodes : List (List (ℕ × ℕ))) (comb : List (ℕ × ℕ))
    (hzero : SegmentZeroSound p n uFuel origRaws finalNodes)
    (hcert : checkFinalTargets p n uFuel mFuel finalNodes [([(0,1)],comb)] = true) :
    (1 : MvPolynomial (Fin n) (ZMod p)) ∈
      Ideal.span {g | ∃ raw ∈ origRaws, g = spolyToMvPoly p n (unpackSPoly uFuel raw)} := by
  have h := segmented_vars_mem_ideal p n uFuel mFuel origRaws finalNodes
    [([(0,1)],comb)] hzero hcert ([(0,1)],comb) (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly, mkeyToMvPoly, mkeyToMvPolyAux_zero] using h

#print axioms segmented_vars_mem_ideal
#print axioms segmented_one_mem_ideal
end MultiplicationBudget.BReflection.TransferWide
