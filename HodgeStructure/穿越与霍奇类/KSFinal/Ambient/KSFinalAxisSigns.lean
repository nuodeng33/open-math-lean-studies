import KSFinalMultiplicity

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [Fintype I] [DecidableEq I]
    (F : Family K I A)

def signs (s : Finset I) (x : A) : Prop := ∀ i, F.τ i x = if i ∈ s then -x else x

omit [DecidableEq I] [Fintype I] in
theorem move_letters (x : A) (w : I → K) (hw : ∀ i, F.τ i x = w i • x)
    (l : List I) :
    (F.letters l).val * x = (l.map w).prod • (x * (F.letters l).val) := by
  induction l with
  | nil => simp [letters_nil]
  | cons a l ih =>
    have ha := F.shift a x
    rw [hw,smul_mul_assoc] at ha
    rw [letters_cons,mul_assoc,ih,mul_smul_comm,← mul_assoc (F.E a),← ha,
      smul_mul_assoc,mul_assoc,List.map_cons,List.prod_cons,smul_smul,mul_comm (w a)]

theorem move_full (s : Finset I) (x : A) (hx : F.signs s x) :
    (F.word Finset.univ).val * x =
      (-1 : K)^s.card • (x * (F.word Finset.univ).val) := by
  let w := fun i => if i ∈ s then (-1:K) else 1
  have hw (i) : F.τ i x = w i • x := by
    rw [hx i]
    unfold w
    split <;> simp
  rw [word,F.move_letters x w hw]
  have h : (Finset.univ.toList.map w).prod = (-1:K)^s.card := by
    rw [Finset.prod_map_toList]
    unfold w
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const]
  rw [h]

theorem axis_sign (j : I) : F.signs (Finset.univ.erase j) (F.E j) := by
  intro i
  by_cases he : i=j <;> simp [F.τ_letter, he]

variable [Invertible (2:K)] (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y)=L (y*x))
include hL

theorem proj_residual (s : Finset I) (x : A) (hx : F.signs s x)
    (hs : s.card+1 ≠ Fintype.card I) : F.proj L x = 0 := by
  rw [proj_val]
  apply Finset.sum_eq_zero
  intro i _
  have hd : ¬∀ j, j ∈ Finset.univ.erase i ↔ j ∈ s := by
    intro h
    have he := Finset.ext h
    apply hs
    rw [← he,Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
  obtain ⟨j,hj⟩ := not_forall.mp hd
  have hz : L (F.E i * x) = 0 := by
    apply F.trace_odd L hL j
    rw [F.τ_mul,F.axis_sign i j,hx j]
    by_cases hh : j ∈ Finset.univ.erase i
    · have ht : j ∉ s := fun h => hj ⟨fun _ => h,fun _ => hh⟩
      rw [ite_eq_left hh,ite_eq_right ht,neg_mul]
    · have ht : j ∈ s := Classical.byContradiction fun h =>
        hj ⟨fun e => (hh e).elim,fun e => (h e).elim⟩
      rw [ite_eq_right hh,ite_eq_left ht,mul_neg]
  rw [hz,mul_zero,zero_smul]

end Family
end
end KSFinal
