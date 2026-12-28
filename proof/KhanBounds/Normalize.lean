module

public import ReverseBounds.History

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

variable {K : Type} [Field K] {V : Space K} {p q : K[X]} {n b : ℕ}

lemma unit_mem (h : History b n V) : (1 : K[X]) ∈ V := by
  induction h with
  | start => exact Submodule.subset_span (by simp)
  | step _ _ _ _ _ ih => exact old_mem ih

lemma scalar_mem (h : (1 : K[X]) ∈ V) (a : K) : C a ∈ V := by
  simpa only [smul_eq_C_mul,mul_one] using V.smul_mem a h

lemma input_pos (hq : q ∈ V) (fresh : p*q ∉ V) : 0 < p.natDegree := by
  by_contra! h
  apply fresh
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),←smul_eq_C_mul]
  exact V.smul_mem _ hq

structure Clean (V : Space K) (f : K[X]) : Prop where
  mem : f ∈ V
  positive : 0 < f.natDegree
  normal : f.Monic
  zero : f.coeff 0 = 0

lemma normalize (hv : (1 : K[X]) ∈ V) (hp : p ∈ V) (pos : 0 < p.natDegree) :
    ∃ (f : K[X]) (a b : K), Clean V f ∧ f.natDegree = p.natDegree ∧
      a ≠ 0 ∧ p = a • f + C b := by
  let w := p - C (p.coeff 0)
  have hw : w.natDegree = p.natDegree := natDegree_sub_C
  have nw : w ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hw
    omega
  have hn := leadingCoeff_ne_zero.mpr nw
  let f := w.leadingCoeff⁻¹ • w
  have eq : f.natDegree = p.natDegree := (natDegree_smul w (inv_ne_zero hn)).trans hw
  refine ⟨f,w.leadingCoeff,p.coeff 0,⟨?_,eq.symm ▸ pos,?_,?_⟩,eq,hn,?_⟩
  · exact V.smul_mem _ (V.sub_mem hp (scalar_mem hv _))
  · rw [Monic.def]
    simp only [f,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hn]
  · simp [f,w,smul_eq_C_mul]
  rw [show w.leadingCoeff • f = w from smul_inv_smul₀ hn w,sub_add_cancel]

theorem normalize_pair (hv : (1 : K[X]) ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (fresh : p*q ∉ V) :
    ∃ f g : K[X], Clean V f ∧ Clean V g ∧ f.natDegree = p.natDegree ∧
      g.natDegree = q.natDegree ∧ f*g ∉ V ∧ adjoin V (p*q) = adjoin V (f*g) := by
  obtain ⟨f,a,b,hf,ef,ha,pf⟩ := normalize hv hp (input_pos hq fresh)
  obtain ⟨g,c,d,hg,eg,hc,qg⟩ := normalize hv hq
    (input_pos hp (show q*p ∉ V by rwa [mul_comm]))
  let v := (a*d) • f + (b*c) • g + C (b*d)
  have mem : v ∈ V := V.add_mem (V.add_mem (V.smul_mem _ hf.mem) (V.smul_mem _ hg.mem))
    (scalar_mem hv _)
  have e : p*q-v = (a*c) • (f*g) := by
    simp only [pf,qg,v,smul_eq_C_mul,map_mul]
    ring
  refine ⟨f,g,hf,hg,ef,eg,?_,?_⟩
  · intro hit
    apply fresh
    have inV := V.smul_mem (a*c) hit
    rw [←e] at inV
    simpa using V.add_mem inV mem
  rw [adjoin_sub _ mem,e,adjoin,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (mul_ne_zero ha hc))]
  rfl

end
end MultiplicationBudget.KhanBounds
