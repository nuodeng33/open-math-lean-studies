module

public import StructureCompetition.RealProjection.Transfer

/-! Pseudo-division with the leading factor retained at every specialized root. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R]
variable {x y w : R →+* ℝ} {a b c : ℝ} {q p : R[X]} {B D : Finset R[X]}

lemma lower_of_coeff {n : ℕ} (hn : 0 < n) (h : p.natDegree ≤ n) (hz : p.coeff n = 0) :
    p.natDegree < n := by
  rcases h.lt_or_eq with he|he
  · exact he
  rw [← he,coeff_natDegree,leadingCoeff_eq_zero] at hz
  exact hz.symm ▸ (natDegree_zero (R := R)).trans_lt hn

def shorten (p : R[X]) := p - C p.leadingCoeff * X^p.natDegree

def cancelTop (p q : R[X]) :=
  C q.leadingCoeff*p - C p.leadingCoeff*(q*X^(p.natDegree-q.natDegree))

theorem shorten_lt (h : 0 < p.natDegree) : (shorten p).natDegree < p.natDegree := by
  apply lower_of_coeff h
  · unfold shorten
    apply (natDegree_sub_le _ _).trans
    exact max_le le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
  rw [shorten,coeff_sub,coeff_natDegree,coeff_C_mul,coeff_X_pow_self,mul_one,sub_self]

theorem shorten_map (h : x p.leadingCoeff = 0) : (shorten p).map x = p.map x := by
  rw [shorten,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,h,map_zero,zero_mul,sub_zero]

theorem cancelTop_lt (hd : q.natDegree ≤ p.natDegree) (hp : 0 < p.natDegree) :
    (cancelTop p q).natDegree < p.natDegree := by
  apply lower_of_coeff hp
  · apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_C_mul_le _ _) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_X_pow_le _) _).trans
      (Nat.add_sub_of_le hd).le)
  rw [cancelTop,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (Nat.sub_le _ _),
    Nat.sub_sub_self hd,coeff_natDegree,coeff_natDegree,mul_comm,sub_self]

lemma cancelTop_value (h : value x a q = 0) :
    value x a (cancelTop p q) = x q.leadingCoeff * value x a p := by
  unfold value at *
  simp only [cancelTop,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    eval_sub,eval_mul,eval_C,h,zero_mul,mul_zero,sub_zero]

theorem pseudo_exists (p : R[X]) (hq : 0 < q.natDegree) :
    ∃ (r : R[X]) (n : ℕ), r.natDegree < q.natDegree ∧
      ∀ (x : R →+* ℝ) (a : ℝ), value x a q = 0 →
        value x a r = x q.leadingCoeff ^ n * value x a p := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases ht : p.natDegree < q.natDegree
    · exact ⟨p,0,ht,by simp⟩
    have hl := cancelTop_lt (le_of_not_gt ht) (hq.trans_le (le_of_not_gt ht))
    obtain ⟨r,n,hr,he⟩ := ih _ (hl.trans_eq h) _ rfl
    refine ⟨r,n+1,hr,fun x a ha => ?_⟩
    rw [he x a ha,cancelTop_value ha,pow_succ,mul_assoc]

end

end StructureCompetition.RealProjection
