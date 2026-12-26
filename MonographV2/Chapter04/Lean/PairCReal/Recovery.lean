module

public import PairCReal.Drops
public import PairCReal.Sufficient

/-! PAIR-CHARTS. Polynomial recovery on the ambient coefficient space, including the singular residue. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

def quartD (P D : ℝ[X]) := P.coeff 22 / 2 - D.coeff 6
def quartE (P D : ℝ[X]) := P.coeff 21 / 2 - D.coeff 5

def drop5 (P : ℝ[X]) (n : ℕ) := P.coeff (n-5) - P.coeff (n-2)*P.coeff (n-3)
def HeadOK (P D : ℝ[X]) :=
  drop5 P 24 / 2 - drop5 D 8 = -quartD P D * quartE P D

def baseZero (P D : ℝ[X]) := data D (quartD P D) (quartE P D) 0 0 0

def jo (P D : ℝ[X]) :=
  P.coeff 20 - ((T (baseZero P D)).coeff 10)^2 - 2*(T (baseZero P D)).coeff 8

def initial (P D : ℝ[X]) := P - core (baseZero P D) (jo P D)

def omegaOne (F : ℝ[X]) := -F.coeff 18/2
def omegaTwo (F : ℝ[X]) := -F.coeff 17/2
def omegaThree (F B : ℝ[X]) :=
  -F.coeff 15/2 - omegaOne F*B.coeff 13 - omegaTwo F*B.coeff 14

def solveBase (P D : ℝ[X]) :=
  let z := baseZero P D
  let F := initial P D
  data D (quartD P D) (quartE P D) (omegaOne F) (omegaTwo F) (omegaThree F (T z*L z))

def normalizedResidual (P D : ℝ[X]) := P - core (solveBase P D) (jo P D)

def assign (p : Base) (j : ℝ) (m : MainRows) : Data :=
  (p,![j,m.1 0,m.1 1,m.1 2,m.1 3],m.2)

def recover (P D : ℝ[X]) : Data :=
  assign (solveBase P D) (jo P D) (restoreRows (solveBase P D) (normalizedResidual P D))

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma Fits.range (h : Fits y P D) :
    (P-core y.1 (y.2.1 0)).natDegree ≤ 16 ∧ (P-core y.1 (y.2.1 0)).coeff 15 = 0 := by
  obtain ⟨u,hu⟩ := aux_exists h.1
  have hval := realized_range y.1 (rows y.2.1 y.2.2) u
  rwa [hu,completed,←sub_sub,add_sub_cancel] at hval

lemma core_top (p : Base) (j : ℝ) :
    (core p j).coeff 22 = 2*(T p).coeff 10 ∧
    (core p j).coeff 21 = 2*(T p).coeff 9 ∧
    (core p j).coeff 20 = ((T p).coeff 10)^2+2*(T p).coeff 8+j ∧
    (core p j).coeff 19 = 2*((T p).coeff 7 + (T p).coeff 10*(T p).coeff 9) := by
  have h : Head 20 (T p*H p) := (T_head p).mul (H_head p) (by decide) (by decide)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := square_drops (T_head p)
  simp only [core,coeff_add,coeff_C_mul,h.top,show (T p*H p).coeff 19 = 0 from h.center,
    h.coeff_zero (by decide : 20 < 21),h.coeff_zero (by decide : 20 < 22),mul_zero,mul_one,
    add_zero,h₁,h₂,h₃,h₄,and_self]

lemma core_entries (h : D-H p ∈ E) (j : ℝ) :
    quartD (core p j) D = p 0 ∧ quartE (core p j) D = p 1 ∧
      drop5 (core p j) 24 / 2 - drop5 D 8 = -p 0 * p 1 := by
  obtain ⟨h₁,h₂,_,h₄⟩ := core_top p j
  obtain ⟨ha,hb,hc⟩ := pivot_drops h
  norm_num [quartD,quartE,drop5,h₁,h₂,h₄,ha,hb,hc]
  ring_nf

theorem known (h : D-H p ∈ E) (he : (P-core p j).natDegree ≤ 18) :
    HeadOK P D ∧ quartD P D = p 0 ∧ quartE P D = p 1 ∧
      P.coeff 20 = ((T p).coeff 10)^2+2*(T p).coeff 8+j := by
  have eq (n : ℕ) (hn : 18 < n) : P.coeff n = (core p j).coeff n := by
    rw [←sub_eq_zero,←coeff_sub]
    exact coeff_eq_zero_of_natDegree_lt (he.trans_lt hn)
  have hd : quartD P D = p 0 := by
    unfold quartD; rw [eq 22 (by decide)];exact (core_entries h j).1
  have hq : quartE P D = p 1 := by
    unfold quartE; rw [eq 21 (by decide)];exact (core_entries h j).2.1
  refine ⟨?_,hd,hq,(eq 20 (by decide)).trans (core_top p j).2.2.1⟩
  rw [HeadOK,hd,hq,show drop5 P 24 = drop5 (core p j) 24 by
    norm_num [drop5,eq 22 (by decide),eq 21 (by decide),eq 19 (by decide)]]
  exact (core_entries h j).2.2

lemma omega_zero (P D : ℝ[X]) : Ω (baseZero P D) = 0 := by
  simp [baseZero,Ω,data]

lemma pivot_same (h : D-H p ∈ E) (hd : quartD P D = p 0) (he : quartE P D = p 1) :
    H p = H (baseZero P D) ∧ L p = L (baseZero P D) ∧ T p = T (baseZero P D)-Ω p := by
  have eh : H p = H (baseZero P D) := by
    rw [baseZero,hd,he]
    exact (congrArg H (old_data h)).trans (same_data ..)
  have el : L p = L (baseZero P D) := by rw [baseZero,hd,he];rfl
  refine ⟨eh,el,?_⟩
  rw [T,T,omega_zero,sub_zero,←eh,←el]

theorem determined (h : D-H p ∈ E) (he : (P-core p j).natDegree ≤ 18) :
    HeadOK P D ∧ p = data D (quartD P D) (quartE P D) (p 5) (p 6) (p 7) ∧ jo P D = j := by
  obtain ⟨hh,ha,hb,hc⟩ := known h he
  have ht := (pivot_same h ha hb).2.2
  have hx := omega_cap p
  refine ⟨hh,by rw [ha,hb];exact old_data h,?_⟩
  rw [jo,hc,ht,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt
      (hx.trans_lt (by decide : 6 < 10)),coeff_eq_zero_of_natDegree_lt
      (hx.trans_lt (by decide : 6 < 8))]
  ring

end
end MultiplicationBudget.PairCReal
