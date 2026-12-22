module

public import StructureCompetition.MatrixPolynomial.SharpRangesStable
public import StructureCompetition.MatrixPolynomial.GlobalStrict
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The displayed integral family and its ordered extrema

Identify the formal antiderivative with the real interval integral.
For 0 < ε < 1/4 the two extrema around each positive integer have
consecutive input labels, with the maximum preceding the minimum.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Set Filter Topology Polynomial

variable {r j : ℕ} {ε : ℝ}

/-- The displayed integral of §3, also for negative upper limits and
the empty product. -/
theorem sharpPoly_integral (r : ℕ) (hr : 1 ≤ r) (ε x : ℝ) :
    (sharpPoly r hr ε).p.eval x =
      ∫ u in (0:ℝ)..x, ∏ i ∈ Finset.range (r-1), ((u-((i:ℝ)+1))^2-ε^2) := by
  let q := sharpDerivPoly r ε
  have hz : (polyIntegral q).eval 0 = 0 := by
    unfold polyIntegral
    rw [Polynomial.eval_finsetSum]
    simp
  have hd (u : ℝ) : HasDerivAt (polyIntegral q).eval (q.eval u) u := by
    have h := (polyIntegral q).hasDerivAt u
    rwa [derivative_polyIntegral] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (q.continuous.intervalIntegrable 0 x)
  rw [hz,sub_zero] at h
  exact h.symm.trans (intervalIntegral.integral_congr (fun u _ => sharpDerivPoly_eval r ε u))

/-- A descending branch determines the orientation at each of its endpoints. -/
theorem descent_turns (P : OddPosLeadPoly) (hj : 2*j+1 < P.numExtr) :
    let a := P.extrPt ⟨2*j,by omega⟩
    let b := P.extrPt ⟨2*j+1,hj⟩
    (∀ᶠ x in 𝓝[≠] a, P.p.eval x < P.p.eval a) ∧
    (∀ᶠ x in 𝓝[≠] b, P.p.eval b < P.p.eval x) := by
  intro a b
  have hab : a < b := P.extrPt_strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hs : StrictAntiOn P.p.eval (Ioo a b) := by
    have he : P.openInterval ⟨2*j+1,by omega⟩ = Ioo a b := by
      ext x
      simp only [OddPosLeadPoly.openInterval,mem_ofPred_eq,dite_eq_left hj,
        dite_eq_left (by omega : 0 < 2*j+1),EReal.coe_lt_coe_iff,mem_Ioo]
      rfl
    rw [← he]
    exact (P.branch_monotonicity _).2 ⟨j,rfl⟩
  have hl : StrictTurningPoint P a :=
    (isLocalExtr_iff_strictTurningPoint _ _).mp (P.extrPt_mem _)
  have hr : StrictTurningPoint P b :=
    (isLocalExtr_iff_strictTurningPoint _ _).mp (P.extrPt_mem _)
  constructor
  · refine hl.resolve_left ?_
    intro h
    obtain ⟨z,hz,hlt⟩ := ((show ∀ᶠ z in 𝓝[>] a, z ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
      (h.filter_mono (nhdsGT_le_nhdsNE _))).exists
    apply hlt.not_ge
    apply ge_of_tendsto ((P.p.continuous.tendsto a).mono_left
      (nhdsWithin_le_nhds (s := Ioi a)))
    filter_upwards [Ioo_mem_nhdsGT hz.1] with x hx
    exact (hs ⟨hx.1,hx.2.trans hz.2⟩ hz hx.2).le
  · refine hr.resolve_right ?_
    intro h
    obtain ⟨z,hz,hlt⟩ := ((show ∀ᶠ z in 𝓝[<] b, z ∈ Ioo a b from Ioo_mem_nhdsLT hab).and
      (h.filter_mono (nhdsLT_le_nhdsNE _))).exists
    apply hlt.not_ge
    apply le_of_tendsto ((P.p.continuous.tendsto b).mono_left
      (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [Ioo_mem_nhdsLT hz.2] with x hx
    exact (hs hz ⟨hz.1.trans hx.1,hx.2⟩ hx.1).le

private noncomputable def pairPoint (ε : ℝ) (k : ℕ) : ℝ :=
  ((k/2:ℕ):ℝ) + 1 + (if Even k then -ε else ε)

private lemma pairPoint_mono (hp : 0 < ε) (hs : ε < 1/4) : StrictMono (pairPoint ε) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold pairPoint
  rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
  · rw [ite_eq_left (show Even k from ⟨m,hm⟩),ite_eq_right
      (show ¬ Even (k+1) by rintro ⟨u,hu⟩;omega),show (k+1)/2 = k/2 by omega]
    linarith
  · have he : ((k/2:ℕ):ℝ) + 1 = (((k+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : k/2+1 = (k+1)/2)
    split_ifs <;> linarith

theorem sharpPoly_extrema_order (r : ℕ) (hr : 1 ≤ r) (hp : 0 < ε) (hs : ε < 1/4) :
    let P := sharpPoly r hr ε
    P.numExtr = 2*(r-1) ∧
    ∀ j : ℕ, j < r-1 → ∃ hj : 2*j+1 < P.numExtr,
      P.extrPt ⟨2*j,by omega⟩ = (j:ℝ)+1-ε ∧ P.extrPt ⟨2*j+1,hj⟩ = (j:ℝ)+1+ε := by
  intro P
  have hmono := pairPoint_mono hp hs
  have hmem (k : ℕ) (hk : k < 2*(r-1)) : pairPoint ε k ∈ P.extrFinset := by
    rw [show P.extrFinset = _ from sharpPoly_extrFinset r hr hp hs]
    refine Finset.mem_biUnion.mpr ⟨k/2,Finset.mem_range.mpr (by omega),?_⟩
    rw [pairPoint,Finset.mem_insert,Finset.mem_singleton]
    split
    · exact Or.inl (by ring)
    exact Or.inr rfl
  have hn : P.numExtr = 2*(r-1) := by
    let f := fun k : Fin (2*(r-1)) => (⟨pairPoint ε k.val,hmem _ k.isLt⟩ : ↥P.extrFinset)
    have hi : Function.Injective f := fun _ _ he => Fin.ext (hmono.injective (congrArg Subtype.val he))
    have hlo := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin,Fintype.card_coe] at hlo
    change 2*(r-1) ≤ P.numExtr at hlo
    have hu : P.numExtr ≤ P.p.natDegree - 1 := P.card_extrFinset_le
    have hd : P.p.natDegree = 2*r-1 := sharpPoly_natDegree r hr ε
    omega
  let f : Fin P.numExtr ↪o ℝ := OrderEmbedding.ofStrictMono (fun k => pairPoint ε k.val)
    (fun _ _ h => hmono (Fin.lt_def.mp h))
  have hf : f = P.extrPt := Finset.orderEmbOfFin_unique' rfl
    (f := f) (fun k => hmem k.val ((show k.val < P.numExtr from k.isLt).trans_eq hn))
  refine ⟨hn,fun j hj => ⟨by omega,?_⟩⟩
  rw [← hf]
  change pairPoint ε (2*j) = _ ∧ pairPoint ε (2*j+1) = _
  rw [pairPoint,pairPoint,ite_eq_left (show Even (2*j) from ⟨j,by omega⟩),
    ite_eq_right (show ¬ Even (2*j+1) by rintro ⟨m,hm⟩;omega),
    show 2*j/2=j by omega,show (2*j+1)/2=j by omega,← sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem sharpPoly_pair_turns (r : ℕ) (hr : 1 ≤ r) (hp : 0 < ε) (hs : ε < 1/4)
    (hj : j < r-1) :
    let p := (sharpPoly r hr ε).p.eval
    let a := (j:ℝ)+1-ε
    let b := (j:ℝ)+1+ε
    (∀ᶠ x in 𝓝[≠] a, p x < p a) ∧ (∀ᶠ x in 𝓝[≠] b, p b < p x) := by
  obtain ⟨hk,ha,hb⟩ := (sharpPoly_extrema_order r hr hp hs).2 j hj
  have h := descent_turns (sharpPoly r hr ε) hk
  dsimp only at h
  rw [ha,hb] at h
  exact h

/-- The prescribed family has uniform private intervals in a full
coefficient neighborhood of each sufficiently small parameter. -/
theorem sharpPoly_private_neighborhood (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ z : Fin r → ℝ, StrictMono z ∧
    ∃ U : Set (CoeffVector (2*r-1)), IsOpen U ∧ coeffVector (2*r-1) (sharpPoly r hr ε).p ∈ U ∧
    ∃ R : ℝ, 0 < R ∧ (∀ i, z i ∈ Icc (-R) R) ∧ ∃ δ : ℝ, ∃ hδ : 0 < δ,
    ∀ a ∈ U, ∃ Q : OddPosLeadPoly, Q.p = fromVector a ∧ Q.p.natDegree = 2*r-1 ∧
      Q.p.derivative.roots.Nodup ∧ Q.p.derivative.roots.card = 2*(r-1) ∧ Q.tau = r ∧
      OrderedDescents Q ∧ PrivateIntervals Q z δ hδ.le ∧
      ∀ L ≥ R, tauBall Q L δ hδ.le = r := by
  filter_upwards [sharpPoly_small r hr] with ε hτ
  have h := sharp_private_stability (sharpPoly r hr ε) (sharpPoly_natDegree r hr ε) (by omega)
  rwa [hτ,show 2*r-1-1 = 2*(r-1) by omega] at h

end StructureCompetition.MatrixPolynomial
