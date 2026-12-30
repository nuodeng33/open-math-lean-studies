import KSFinalDyScan

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


theorem scan_fold (a v : ℕ) (P : ℤ[X]) :
    scan (a+1) v P+scan (a+1) (2^a+v) P=2*scan a v P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    linarith
  | monomial k b =>
    rw [monomial_scan,monomial_scan,monomial_scan,
      show k+(2^a+v)=2^a+(k+v) by omega,← add_mul,(fold a (k+v)).1,mul_assoc]

theorem double_norm {a e : ℕ} (h : e≤a) :
    Fermat.norm (a+1) e=(1+X^(2^a))*Fermat.norm a e := by
  have hn : modulus e≠0 := fun h => by
    have he := congrArg (Polynomial.eval (0:ℤ)) h
    simp [modulus] at he
  apply mul_right_cancel₀ hn
  rw [Fermat.norm_pull (h.trans (Nat.le_succ a)),mul_assoc,Fermat.norm_pull h,
    modulus,modulus,pow_succ,pow_mul]
  ring

theorem scan_layer {e a : ℕ} (h : e≤a) (v : ℕ) (P : ℤ[X]) :
    scan a v (Fermat.norm a e*P)=2^(a-e)*scan e v P := by
  induction a, h using Nat.le_induction with
  | base =>
    rw [Fermat.norm_top,one_mul,Nat.sub_self,pow_zero,one_mul]
  | succ a ha ih =>
    rw [double_norm ha,mul_assoc,add_mul,one_mul,map_add,shift_scan,scan_fold,ih,
      show a+1-e=a-e+1 by omega,pow_succ]
    ring

variable {a b d : ℕ} {c : ℤ}

def atLevel (T : Tree (Level a) d) (e : Fin (a+1)) : Row d :=
  fun i => T i (some e)

def rawScore (b : ℕ) (c : ℤ) (T : Tree (Level a) d) (e : Fin (a+1)) :=
  familyScore 1 (2^b) c (atLevel T e)

theorem sum_layers (b : ℕ) (c : ℤ) (T : Tree (Level a) d) :
    familyScore 1 (2^b) c (gather (weight a) T) =
      ∑ e : Fin (a+1), Fermat.norm a e.val*rawScore b c T e := by
  have he (i) : gather (weight a) T i =
      ∑ e : Fin (a+1), Fermat.norm a e.val*T i (some e) := by
    rw [gather_eval,charge,Fintype.sum_option,show weight a none=0 from rfl,zero_mul,zero_add]
    rfl
  simp only [familyScore,he,← Finset.sum_sub_distrib,rawScore,atLevel,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every actual conjugate signature of the complete dyadic tower. -/
def observed (b : ℕ) (c : ℤ) (T : Tree (Level a) d) :=
  ∀ v, ∑ e : Fin (a+1), 2^(a-e.val)*scan e.val v (rawScore b c T e)=0

theorem observed_iff (b : ℕ) (c : ℤ) (T : Tree (Level a) d) :
    observed b c T ↔ admitted a b c T := by
  rw [admitted,legal,← scan_exact,sum_layers,observed]
  apply forall_congr'
  intro v
  rw [map_sum]
  simp only [fun e : Fin (a+1) => scan_layer (show e.val≤a by omega) v (rawScore b c T e)]

theorem complete (hd : 0<d) (hh : b*d≤a)
    {T U : Tree (Level a) d} (ht : observed b c T) (hu : observed b c U) :
    T-U∈assembled a b d c ↔ (2:ℤ)^b∣value T-value U :=
  quotient hd hh ((observed_iff b c T).mp ht) ((observed_iff b c U).mp hu)

end Weight

end Dyadic
end
end KSFinal
