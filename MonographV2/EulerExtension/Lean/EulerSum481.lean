import EulerLocal481

/-! A local generator count using the finite zero set and the transverse
germs of an actual relative section. Every choice of lifts, charts and signs
gives the same answer in the original twisted top group. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open Set
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

def Counts (F : Finset Plane) (a : Plane → twisted25) : Prop :=
  ∀ R ∈ F, LocalSign R (a R)

lemma multiples {g : twisted25} (hg : g + g = 0) (n : ℕ) :
    n • g = (n % 2) • g := by
  calc
    n • g = (n % 2 + n / 2 * 2) • g := by rw [Nat.mul_comm (n/2),Nat.mod_add_div]
    _ = (n % 2) • g := by rw [add_smul,mul_smul,two_smul,hg,smul_zero,add_zero]

theorem index_formula {p : E32} (hi : AlgebraicIndependent ℚ p) (F : Finset Plane)
    (hF : prescribedZeros p F) (hc : F.card % 2 = OrderedB.N % 2)
    {g : twisted25} (hg : g + g = 0) (gen : ∀ a : twisted25, a = 0 ∨ a = g) :
    (∃ a, Counts F a) ∧ ∀ a, Counts F a → (∑ R ∈ F, a R) = OrderedB.N • g := by
  have hb (R : Plane) (hr : R ∈ F) := B_has_path hi R (hF.1 R hr)
  constructor
  · have choose_one (R : Plane) : ∃ u : twisted25, R ∈ F → LocalSign R u := by
      by_cases hr : R ∈ F
      · obtain ⟨a,ha⟩ := B_local_exists R (hb R hr)
        exact ⟨a,fun _ => ha⟩
      · exact ⟨0,fun h => (hr h).elim⟩
    choose a ha using choose_one
    exact ⟨a,ha⟩
  · intro a ha
    calc
      (∑ R ∈ F, a R) = ∑ _R ∈ F, g := Finset.sum_congr rfl
        (fun R h => B_local_eq hg gen (hb R h) (ha R h))
      _ = OrderedB.N • g := by
        rw [Finset.sum_const,multiples hg F.card,multiples hg OrderedB.N,hc]

theorem actual_local_count :
    ∃ (p : E32) (F : Finset Plane) (g : twisted25),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      F.card % 2 = OrderedB.N % 2 ∧ prescribedZeros p F ∧
      g + g = 0 ∧ (∀ u : twisted25, u = 0 ∨ u = g) ∧
      (∃ a, Counts F a) ∧ ∀ a, Counts F a → (∑ R ∈ F, a R) = OrderedB.N • g := by
  obtain ⟨p,F,hp,hi,ho,he,hc,hF⟩ := actual_zero_family
  obtain ⟨g,hg,gen⟩ := possible_generator
  exact ⟨p,F,g,hp,hi,ho,he,hc,hF,hg,gen,index_formula hi F hF hc hg gen⟩

theorem actual_count_zero (h : Even OrderedB.N) :
    ∃ (p : E32) (F : Finset Plane), 0 < p (Fin.last 32) ∧
      AlgebraicIndependent ℚ p ∧ p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      prescribedZeros p F ∧ (∃ a, Counts F a) ∧ ∀ a, Counts F a → (∑ R ∈ F, a R) = 0 := by
  obtain ⟨p,F,g,hp,hi,ho,he,_,hF,hg,_,hex,hcount⟩ := actual_local_count
  refine ⟨p,F,hp,hi,ho,he,hF,hex,fun a ha => ?_⟩
  rw [hcount a ha,multiples hg,Nat.even_iff.mp h,zero_smul]

#print axioms actual_local_count
#print axioms actual_count_zero
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
