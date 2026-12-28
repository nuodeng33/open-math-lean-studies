import Ch10Closure.PromotionFullRank
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.List.GetD
namespace Ch10Closure.PromotionFullRank
open Polynomial
noncomputable section
abbrev F8Ring := ZMod 1009
 theorem toPoly_append_zero (p:List F8Ring) : toPoly (p++[0])=toPoly p := by
  induction p with
  | nil=>simp [toPoly]
  | cons a p ih=>simp [toPoly,ih]
 theorem toPoly_trim_rev (p:List F8Ring) :
    toPoly ((p.dropWhile (·==0)).reverse)=toPoly p.reverse := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases h:a=0
    · subst a
      simp [List.reverse_cons,toPoly_append_zero,ih]
    · simp [h]
 theorem toPoly_listTrim (p:List F8Ring) : toPoly (listTrim p)=toPoly p := by
  simpa only [listTrim,List.reverse_reverse] using toPoly_trim_rev p.reverse
 theorem toPoly_replicate_append (n:Nat) (p:List F8Ring) :
    toPoly (List.replicate n 0++p)=X^n*toPoly p := by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,toPoly,map_zero,zero_add,ih,pow_succ];ring
 theorem toPoly_listSubShift (p d:List F8Ring) (s:Nat) (c:F8Ring) :
    toPoly (listSubShift p d s c)=toPoly p-X^s*C c*toPoly d := by
  rw [listSubShift,toPoly_listAdd,toPoly_replicate_append,toPoly_listScale,map_neg]
  ring
 theorem listRemStep_mod (d:List F8Ring) (hd:(toPoly d).Monic) (fuel:Nat) (p:List F8Ring) :
    toPoly (listRemStep d fuel p) %ₘ toPoly d = toPoly p %ₘ toPoly d := by
  induction fuel generalizing p with
  | zero=>rfl
  | succ fuel ih=>
    simp only [listRemStep]
    split
    · rw [ih]
      apply Polynomial.modByMonic_eq_of_dvd_sub hd
      rw [toPoly_listSubShift,toPoly_listTrim]
      refine ⟨-(X^((listTrim p).length-d.length)*C ((listTrim p).getD ((listTrim p).length-1) 0)),?_⟩
      ring
    · rw [toPoly_listTrim]
 theorem listRemMod1009_correct (p d:List F8Ring) (hd:(toPoly d).Monic)
    (hdeg:(toPoly (listRemMod1009 p d)).degree<(toPoly d).degree) :
    toPoly (listRemMod1009 p d)=toPoly p %ₘ toPoly d := by
  have h:=listRemStep_mod d hd (p.length+1) p
  change toPoly (listRemMod1009 p d) %ₘ toPoly d = _ at h
  have : Nontrivial F8Ring := ⟨0,1,by decide⟩
  have eq : toPoly (listRemMod1009 p d) %ₘ toPoly d = toPoly (listRemMod1009 p d) :=
    (Polynomial.modByMonic_eq_self_iff hd).mpr hdeg
  exact eq.symm.trans h
 theorem toPoly_coeff_zero_of_len_le (p:List F8Ring) (i:Nat) (hi : p.length ≤ i) :
    (toPoly p).coeff i=0 := by
  rw [toPoly_listCoeff,listCoeff,List.getD_eq_default _ _ hi]
 theorem toPoly_deg_lt_of_len_le (p:List F8Ring) (n:Nat) (h : p.length ≤ n) :
    (toPoly p).degree<(n:WithBot Nat) :=
  (Polynomial.degree_lt_iff_coeff_zero _ n).mpr (fun i hi=>toPoly_coeff_zero_of_len_le p i (h.trans hi))
 theorem monic_deg12_of_list (d:List F8Ring) (hlen:d.length=13) (hlead:listCoeff d 12=1) :
    (toPoly d).Monic ∧ (toPoly d).degree=12 := by
  have hcoeff:(toPoly d).coeff 12=1:= (toPoly_listCoeff d 12).trans hlead
  have hdeg:(toPoly d).degree≤12:=by
    apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
    intro i hi
    exact toPoly_coeff_zero_of_len_le d i (by rw [hlen]; exact Nat.succ_le_of_lt (by exact_mod_cast hi))
  exact ⟨Polynomial.monic_of_degree_le 12 hdeg hcoeff,
    Polynomial.degree_eq_of_le_of_coeff_ne_zero (n:=12) hdeg (hcoeff.trans_ne (show (1:F8Ring) ≠ 0 by decide))⟩
#print axioms listRemMod1009_correct
end
end Ch10Closure.PromotionFullRank
