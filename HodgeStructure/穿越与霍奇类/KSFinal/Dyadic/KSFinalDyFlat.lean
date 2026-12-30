import KSFinalDyNormal
import Mathlib.Data.Multiset.Count

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

variable {a : ℕ} {S : Word}

theorem val_cons (a : ℕ) (x : Letter) (S : Word) :
    val a (x ::ₘ S) = mark a x + val a S := by simp [val]

theorem bit_count (h : Flat a S) :
    (val a S).2=(S.count half:ZMod 2) := by
  induction S using Multiset.induction_on with
  | empty => simp [val]
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := Multiset.forall_mem_cons.mp h
    rw [val_cons,Prod.snd_add,ih hs]
    cases x with
    | half => simp [mark,chargeB,add_comm]
    | node b e j =>
      change e=a at hx
      subst e
      simp [mark,chargeB]

theorem coeff_count (h : Flat a S) (j : ℕ) :
    (val a S).1.coeff j=(S.count (node false a j):ℤ)-(S.count (node true a j):ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp [val]
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := Multiset.forall_mem_cons.mp h
    rw [val_cons,Prod.fst_add,coeff_add,ih hs]
    cases x with
    | half => simp [mark,chargeP]
    | node b e k =>
      change e=a at hx
      subst e
      cases b <;> by_cases he : k=j <;>
        simp [mark,chargeP,norm_top,coeff_X_pow,he,Ne.symm] <;> omega

theorem partner {x : Letter} (h : Flat a (x ::ₘ S))
    (hz : val a (x ::ₘ S)=0) : opposite x∈S := by
  obtain ⟨hx,hs⟩ := Multiset.forall_mem_cons.mp h
  by_contra hn
  have hn' := Multiset.count_eq_zero_of_notMem hn
  cases x with
  | half =>
    have he := bit_count h
    rw [hz,Multiset.count_cons_self] at he
    rw [opposite] at hn'
    simp [hn'] at he
  | node b e j =>
    change e=a at hx
    subst e
    have he := coeff_count h j
    rw [hz] at he
    cases b <;> simp [opposite] at hn' <;> simp [hn'] at he <;> omega

theorem flat_makes (h : Flat a S) (hz : val a S=0) : Makes a S := by
  induction S using Multiset.case_strongInductionOn with
  | h₀ => exact .nil
  | h₁ x S ih =>
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem (partner h hz)
    have he : x ::ₘ opposite x ::ₘ T = pair x+T := by simp [pair,atom]
    have hf : Flat a T := (Multiset.forall_mem_cons.mp (Multiset.forall_mem_cons.mp h).2).2
    rw [he,val_add,val_pair,zero_add] at hz
    rw [he]
    exact .add (.duo x) (ih T (Multiset.lt_cons_self _ _).le hf hz)

theorem exact_makes (h : ∀ x∈S, live a x) :
    Makes a S ↔ val a S=0 := by
  refine ⟨makes_zero,?_⟩
  intro hz
  obtain ⟨T,hT,he,hu⟩ := normalize h
  have hm := flat_makes hT (he.trans hz)
  simpa using hu 0 (by simpa using hm)

end Fermat

end Dyadic
end
end KSFinal
