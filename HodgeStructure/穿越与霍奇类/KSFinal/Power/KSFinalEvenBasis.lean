import KSFinalThirtyTwo
import KSFinalAssemble

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

namespace Frame
variable (B : Frame Q n)


/-- Conjugation by tail letters detects whether the corresponding
    generator pair occurs in an even monomial. -/
def tests : Family K (Fin n) (CliffordAlgebra Q) where
  E i := ι Q (B.b i.succ)
  ν i := Q (B.b i.succ)
  nz i := B.norm i.succ
  sq i := by rw [ι_sq_scalar,Algebra.algebraMap_eq_smul_one]
  anti i j h := ι_mul_ι_comm_of_isOrtho (B.orth ((Fin.succ_injective _).ne h))

def basisList (l : List (Fin n)) : even Q := (l.map B.test).prod

def basic (s : Finset (Fin n)) := B.basisList s.toList

theorem list_cons (i : Fin n) (l : List (Fin n)) :
    B.basisList (i::l) = B.test i * B.basisList l := by
  rw [basisList,basisList,List.map_cons,List.prod_cons]

theorem basic_unit (s : Finset (Fin n)) : IsUnit (B.basic s).val := by
  unfold basic
  induction s.toList with
  | nil => exact isUnit_one
  | cons i l h => rw [list_cons]; exact (B.test_unit i).mul h

theorem tests_head (i : Fin n) :
    B.tests.τ i (ι Q (B.b 0)) = -(ι Q (B.b 0)) := by
  apply (B.tests.isUnit i).mul_right_cancel
  rw [B.tests.shift,neg_mul]
  exact ι_mul_ι_comm_of_isOrtho (B.orth (Fin.succ_ne_zero i))

theorem tests_pair (i j : Fin n) :
    B.tests.τ i (B.test j).val = if i = j then -(B.test j).val else (B.test j).val := by
  change B.tests.τ i (B.tests.E j * ι Q (B.b 0)) = _
  rw [B.tests.τ_mul,B.tests.τ_letter,B.tests_head]
  split
  · rw [mul_neg]; rfl
  · rw [neg_mul_neg]; rfl

theorem tests_list (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    B.tests.τ i (B.basisList l).val =
      if i ∈ l then -(B.basisList l).val else (B.basisList l).val := by
  induction l with
  | nil =>
    rw [ite_eq_right (by simp : i ∉ ([] : List (Fin n)))]
    exact B.tests.τ_one i
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [list_cons, Subalgebra.coe_mul,B.tests.τ_mul,tests_pair,ih ht]
    by_cases h : i = j
    · subst j
      simp [hj]
    · by_cases hi : i ∈ l <;> simp [hi,h]

theorem tests_basic (i : Fin n) (s : Finset (Fin n)) :
    B.tests.τ i (B.basic s).val = if i ∈ s then -(B.basic s).val else (B.basic s).val := by
  simpa only [basic,Finset.mem_toList] using B.tests_list i s.toList s.nodup_toList

def combine : (Finset (Fin n) → K) →ₗ[K] even Q where
  toFun f := ∑ s, f s • B.basic s
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_smul,Finset.smul_sum,smul_eq_mul]

variable [Invertible (2:K)]

theorem combine_injective : Function.Injective B.combine := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f h
  have h0 := congrArg (even Q).val.toLinearMap h
  change (even Q).val.toLinearMap (∑ s, f s • B.basic s) = _ at h0
  rw [map_sum,map_zero] at h0
  simp only [map_smul] at h0
  have hs (s : Finset (Fin n)) (i : Fin n) :
      B.tests.τ i (f s • (B.basic s).val) =
        if i ∈ s then -(f s • (B.basic s).val) else f s • (B.basic s).val := by
    rw [map_smul,tests_basic]
    split <;> simp
  funext s
  have hy := signs_independent B.tests.τ (fun t => f t • (B.basic t).val) hs h0 s
  exact (smul_eq_zero.mp hy).resolve_right (B.basic_unit s).ne_zero

theorem combine_bijective : Function.Bijective B.combine := by
  let := finite_even Q B.b
  have hd : Module.finrank K (Finset (Fin n) → K) = Module.finrank K (even Q) := by
    rw [Module.finrank_pi,Fintype.card_finset,Fintype.card_fin,rank_even B.b _ (B.norm 0)]
  exact ⟨B.combine_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp B.combine_injective⟩

end Frame
end
end KSFinal
