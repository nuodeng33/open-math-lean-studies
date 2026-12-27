import FirstPeakOcticForceScalar
import FirstPeakOcticSectors
import FirstPeakOcticForceEnd

/-! Disjoint octic scale regimes. The criterion applies to either choice of the physical displacement scale, including equality in the forcing bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

inductive Bands (R W U V : Γ) : Prop where
  | mixed (larger : max (V^2) (R^6)<U)
      (both : W*max (U^2) (R^4)<V)
      (force : W*R^2≤U*V) : Bands R W U V
  | even (larger : max (V^2) (R^6)<U)
      (small : V≤W*U^2)
      (gap : R^2<U)
      (force : R^2≤U^3) : Bands R W U V
  | odd (smaller : U≤V^2)
      (gap : R^3<V)
      (both : W*max ((V^2)^2) (R^4)<V)
      (force : W*R^2≤V^3) : Bands R W U V
  | target (smaller : U≤R^6)
      (gap : V<R^3)
      (both : W*R^4<V)
      (force : W≤R^4*V) : Bands R W U V

theorem classify {R W U V : Γ} (hr : 0<R) (r : R<1) (u : U≤1) (v : V≤1)
    (w : W≤R^3) (p : 0<W) (sep : V≠R^3)
    (k : W*R^2≤bound R U V*max V (W*bound R U V^2)) : Bands R W U V := by
  have rr : 0<R^2 := pow_pos hr 2
  have low : R^4<R^2 := by
    rw [show R^4=R^2*R^2 from pow_add R 2 2]
    exact mul_lt_of_lt_one_right rr (pow_lt_one₀ zero_le r (by decide))
  have ww : W<1 := w.trans_lt (pow_lt_one₀ zero_le r (by decide))
  have compare {S : Γ} (s : S≤1)
      (f : W*R^2≤S*max V (W*S^2)) :
      (W*max (S^2) (R^4)<V ∧ W*R^2≤S*V) ∨
      (V≤W*S^2 ∧ R^2<S ∧ R^2≤S^3) := by
    rcases le_or_gt V (W*S^2) with q|q
    · rw [max_eq_right q,show S*(W*S^2)=W*S^3 by
        rw [mul_left_comm,pow_succ' S 2]] at f
      have k' := le_of_mul_le_mul_left f p
      have j : R^2<S := by
        by_contra! h
        have b : S^3≤R^4 := (pow_le_pow_left₀ zero_le h _).trans
          (by rw [←pow_mul];exact pow_le_pow_of_le_one zero_le r.le (by decide))
        exact low.not_ge (k'.trans b)
      exact Or.inr ⟨q,j,k'⟩
    rw [max_eq_left q.le] at f
    have e := f.trans (mul_le_of_le_one_left zero_le s)
    have e' : W*R^4<V := (mul_lt_mul_of_pos_left low p).trans_le e
    refine Or.inl ⟨?_,f⟩
    rcases le_total (S^2) (R^4) with e|e
    · rw [max_eq_right e];exact e'
    rw [max_eq_left e];exact q
  unfold bound at k
  rcases le_or_gt U (max (V^2) (R^6)) with s|s
  · rw [max_eq_right s] at k
    rcases lt_or_gt_of_ne sep with h|h
    · have b : V^2≤R^6 := (pow_le_pow_left₀ zero_le h.le 2).trans_eq (pow_mul R 3 2).symm
      rw [max_eq_right b] at k s
      rcases compare (pow_le_one₀ zero_le r.le) k with ⟨d,f⟩|⟨_,d,_⟩
      · have b0 : W*R^4<V := (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le).trans_lt d
        refine .target s h b0 ?_
        apply le_of_mul_le_mul_right _ rr
        rw [show R^4*V*R^2=R^6*V by rw [mul_right_comm,←pow_add]]
        exact f
      exact False.elim ((pow_le_pow_of_le_one zero_le r.le (by decide : 2≤6)).not_gt d)
    have b : R^6≤V^2 := (pow_mul R 3 2).le.trans (pow_le_pow_left₀ zero_le h.le 2)
    rw [max_eq_left b] at k s
    rcases compare (pow_le_one₀ zero_le v) k with ⟨d,f⟩|⟨q,_,_⟩
    · exact .odd s h d (f.trans_eq (pow_succ V 2).symm)
    have p' := (pow_pos hr 3).trans h
    have d : (V^2)^2≤V := by
      rw [←pow_mul]
      exact (pow_le_pow_of_le_one zero_le v (by decide : 1≤2*2)).trans (pow_one _).le
    exact False.elim ((q.trans (mul_le_mul_of_nonneg_left d zero_le)).not_gt
      (mul_lt_of_lt_one_left p' ww))
  rw [max_eq_left s.le] at k
  rcases compare u k with ⟨e,f⟩|⟨e,r',f⟩
  · exact .mixed s e f
  exact .even s e r' f

#print axioms classify
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force

/-! The finite, reciprocal quartic and unscaled chart at a large constant all have separated odd direction and satisfy the same four alternatives. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hq : retainedAway q) (hf : Odd (firstInertia q))
    (e : Eighth A (original K σ) ρ)

structure DirectionTest (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (ρ z : K) : Prop where
  first : left A.valuation Y (shifted w z)<1
  second : right A.valuation Y (shifted w z)<1
  split : Bands (A.valuation ρ) (A.valuation (Y.coeff 29))
    (left A.valuation Y (shifted w z)) (right A.valuation Y (shifted w z))

include hc hs hq hf e

theorem choose {z : K} (hz : z=1 ∨ z=(inputAt (original K σ) ρ).t⁻¹)
    (s : A.valuation (z*(inputAt (original K σ) ρ).s)<1)
    (r : A.valuation (z*(inputAt (original K σ) ρ).r)<1) :
    DirectionTest A (targetAt (original K σ) ρ) (inputAt (original K σ) ρ) ρ z := by
  let v := A.valuation
  let Y := targetAt (original K σ) ρ
  let w := inputAt (original K σ) ρ
  let U := left v Y (shifted w z)
  let V := right v Y (shifted w z)
  have c (i : Fin 31) : v (3*Y.coeff i.val/8)<1 := by
    have n3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
    have n8 : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
    rw [map_div₀,map_mul,n3,n8,one_mul,div_one]
    exact (e.passage.model hc).small i
  have u : U<1 := max_lt (v.map_sub_lt e.a (c 30)) (max_lt e.f s)
  have b : V<1 := max_lt (v.map_sub_lt e.b (c 29)) (max_lt e.g r)
  have p := original_powers hc e.passage
  refine ⟨u,b,classify (v.pos_iff.mpr e.passage.nz) p.rho u.le b.le p.small
    (v.pos_iff.mpr p.positive) (separate_shift hs hq e.passage e.d hz) ?_⟩
  have u' : max (v (evenHead Y w)) (v w.f)≤U := max_le_max le_rfl (le_max_left _ _)
  have b' : max (v (oddHead Y w)) (v w.g)≤V := max_le_max le_rfl (le_max_left _ _)
  exact (core hc hs hf e.passage e.d).trans (monotone u' b')

theorem tests :
    let Y := targetAt (original K σ) ρ
    let w := inputAt (original K σ) ρ
    (A.valuation w.t≤1 ∧ DirectionTest A Y w ρ 1) ∨
    (∃ o, Growth A Y w o ∧ Response A Y w o ∧ DirectionTest A Y w ρ w.t⁻¹ ∧
      (1≤A.valuation ((w.t⁻¹)^2*w.c) → DirectionTest A Y w ρ 1)) := by
  intro Y w
  rcases le_or_gt (A.valuation w.t) 1 with t|t
  · obtain ⟨s,r⟩ := short hc hs hf e.passage e.a e.b e.d e.f e.g t
    exact .inl ⟨t,choose hc hs hq hf e (.inl rfl) (by rwa [one_mul]) (by rwa [one_mul])⟩
  obtain ⟨o,b⟩ := actual_growth hc e.passage e.a e.b e.d e.f e.g t
  refine .inr ⟨o,b,response b (e.passage.model hc) hc e.a,choose hc hs hq hf e (.inr rfl) b.quadratic
    (b.linear.trans_lt b.active.small),?_⟩
  intro k
  have low (x : K) : A.valuation x≤A.valuation ((w.t⁻¹)^2*w.c*x) := by
    rw [map_mul]
    exact le_mul_of_one_le_left zero_le k
  apply choose hc hs hq hf e (.inl rfl)
  · rw [one_mul]
    exact (low _).trans_lt b.product
  rw [one_mul]
  exact (low _).trans_lt (b.effect.trans_lt b.active.small)

#print axioms choose
#print axioms tests
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
