module
public import DropUnion.AZeroSeam
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

/-- Actual C fifth coordinates jointly recovered at a fixed prefix. The mean M and sign-normalized
square N are original polynomials, with no assumptions on competitor guard. -/
theorem cFifth_unique (p : PrefixParams) (hD : p.D0_drop≠0)
    {a a' j k l m j' k' l' m' : ℝ} {E E' : ℝ[X]} (hE : E∈EPlus_sub) (hE' : E'∈EPlus_sub)
    (hj : 0<j) (hj' : 0≤j') (hg : cGuard1 p j l≠0 ∨ cGuard2 p j m≠0)
    (hEq : cFifth p (lowN p a E) (lowN p j (lowCpart p k l m)) -
      cFifth p (lowN p a' E') (lowN p j' (lowCpart p k' l' m')) ∈ V_sub p) :
    a'=a ∧ E'=E ∧ j'=j ∧ k'=k ∧ l'=l ∧ m'=m := by
  obtain ⟨ha,he,hn⟩ := cFifth_mean_recovery p hD a a' j j'
    hE hE' (lowCpart_mem p k l m) (lowCpart_mem p k' l' m') hEq
  rw [lowN_Csquare,lowN_Csquare] at hn
  exact ⟨ha,he,cSquare_unique_positive p hD hj hj' hg hn⟩

lemma aN_mem_VPlus (p : PrefixParams) (q j : ℝ) {E : ℝ[X]} (hE : E∈EPlus_sub) :
    aN p q j E∈VPlus_sub p := by
  obtain ⟨a,b,c,rfl⟩ := (mem_EPlus_iff E).mp hE
  exact (mem_VPlus_iff _ _).mpr ⟨q,j,a,b,c,rfl⟩

/-- For the original A terminal chart away from the exact q-positive exceptional locus,
all terminal mean and square coordinates are recovered at the same fifth representative. -/
theorem aTerminal_positive_unique (p : PrefixParams) {a b ω q j q' j' : ℝ}
    {P E E' u u' : ℝ[X]} (hP : P∈EPlus_sub) (hE : E∈EPlus_sub) (hE' : E'∈EPlus_sub)
    (h_om : p.h+a-p.d0≠0) (hDab : p.D_guard a b≠0)
    (hu : u∈VPlus_sub p) (hu' : u'∈VPlus_sub p) (hq : 0<q) (hq' : 0≤q')
    (hg : ¬ (j=q*ω ∧ ∃ t:ℝ,E=C q*P+C t*monicQuartic a b))
    (hEq : aTerminal (M_A_poly p a b ω P) u (aN p q j E) -
      aTerminal (M_A_poly p a b ω P) u' (aN p q' j' E')∈aOld p a b ω P) :
    u'=u ∧ q'=q ∧ j'=j ∧ E'=E := by
  obtain ⟨huu,hn⟩ := aTerminal_mean_recovery p hP h_om hDab hu hu'
    (aN_mem_VPlus p q j hE) (aN_mem_VPlus p q' j' hE') hEq
  obtain ⟨hqq,hjj,hEE⟩ := aSquare_q_positive_competitor p hP hE hE' h_om hDab hq hq' hn
  exact ⟨huu,hqq,hjj,hEE.resolve_right hg⟩

/-- Original A q=0,j-positive terminal chart: same fixed fifth representative;
the generic competitor has no q=0 requirement in advance. -/
theorem aTerminal_zero_q_unique (p : PrefixParams) (hD : p.D0_drop≠0)
    {a b ω j k l m q' j' k' l' m' : ℝ} {P u u' : ℝ[X]}
    (hP : P∈EPlus_sub) (h_om : p.h+a-p.d0≠0) (hDab : p.D_guard a b≠0)
    (hu : u∈VPlus_sub p) (hu' : u'∈VPlus_sub p) (hj : 0<j) (hj' : 0≤j')
    (hg : cGuard1 p j l≠0 ∨ cGuard2 p j m≠0)
    (hEq : aTerminal (M_A_poly p a b ω P) u (aN p 0 j (lowCpart p k l m)) -
      aTerminal (M_A_poly p a b ω P) u' (aN p q' j' (lowCpart p k' l' m'))∈aOld p a b ω P) :
    u'=u ∧ q'=0 ∧ j'=j ∧ k'=k ∧ l'=l ∧ m'=m := by
  obtain ⟨huu,hn⟩ := aTerminal_mean_recovery p hP h_om hDab hu hu'
    (aN_mem_VPlus p 0 j (lowCpart_mem p k l m))
    (aN_mem_VPlus p q' j' (lowCpart_mem p k' l' m')) hEq
  exact ⟨huu,aZero_q_seam_unique p hD a b ω hP hj hj' hg hn⟩

#print axioms cFifth_unique
#print axioms aTerminal_positive_unique
#print axioms aTerminal_zero_q_unique
end
end MultiplicationBudget.DropUnion
