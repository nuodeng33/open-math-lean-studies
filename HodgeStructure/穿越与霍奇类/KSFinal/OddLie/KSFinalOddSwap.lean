import KSFinalAxisSigns

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

def propEq (x y : A) := ∃ c : ℚ, c ≠ 0 ∧ x=c • y

theorem propEq.refl (x : A) : propEq x x := ⟨1,one_ne_zero,(one_smul ℚ _).symm⟩

theorem propEq.trans {x y z : A} (h : propEq x y) (k : propEq y z) : propEq x z := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,hf⟩ := k
  exact ⟨c*d,mul_ne_zero hc hd,by rw [he,hf,smul_smul]⟩

theorem propEq.mem {x y : A} (h : propEq x y) (Q : Submodule ℚ A) : x∈Q ↔ y∈Q := by
  obtain ⟨c,hc,he⟩ := h
  rw [he]
  exact ⟨fun h => by simpa [inv_smul_smul₀ hc] using Q.smul_mem c⁻¹ h,Q.smul_mem c⟩

theorem propEq.mul_left {x y : A} (h : propEq x y) (z : A) : propEq (z*x) (z*y) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,by rw [he,mul_smul_comm]⟩

theorem propEq.mul_right {x y : A} (h : propEq x y) (z : A) : propEq (x*z) (y*z) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,by rw [he,smul_mul_assoc]⟩

theorem shuffled {l k : List I} (h : l.Perm k) :
    propEq (F.letters l).val (F.letters k).val := by
  classical
  induction h with
  | nil => exact propEq.refl _
  | cons i _ ih =>
    rw [F.letters_cons,F.letters_cons]
    exact ih.mul_left _
  | swap i j t =>
    by_cases he : i=j
    · subst i;exact propEq.refl _
    refine ⟨-1,by norm_num,?_⟩
    simp only [Family.letters_cons,neg_one_smul]
    rw [← mul_assoc,F.anti j i (Ne.symm he),neg_mul,mul_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable [DecidableEq I]

theorem insert_letter (i : I) (s : Finset I) (h : i∉s) :
    propEq (F.E i * (F.word s).val) (F.word (insert i s)).val := by
  have hl : (i::s.toList).Nodup := List.nodup_cons.mpr
    ⟨fun hi => h (Finset.mem_toList.mp hi),s.nodup_toList⟩
  have he := shuffled F (List.toFinset_toList hl).symm
  rw [F.letters_cons,List.toFinset_cons,Finset.toList_toFinset] at he
  exact he

theorem erase_letter (i : I) (s : Finset I) (h : i∈s) :
    propEq (F.E i * (F.word s).val) (F.word (s.erase i)).val := by
  have he := insert_letter F i (s.erase i) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase h] at he
  obtain ⟨c,hc,hv⟩ := he
  refine ⟨c⁻¹ * F.ν i,mul_ne_zero (inv_ne_zero hc) (F.nz i),?_⟩
  have hg := congrArg (fun x => F.E i * x) hv
  change F.E i * (F.E i * _) = F.E i * (c • _) at hg
  rw [← mul_assoc,F.sq,smul_mul_assoc,one_mul,mul_smul_comm] at hg
  rw [mul_smul,hg,inv_smul_smul₀ hc]

end OddLie
end
end KSFinal
