module

public import OriginalBlocks.Tail
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset ActivationBudget
noncomputable section

/-- Number of full blocks, with the (possibly empty) last remainder merged
into the last full block. -/
def blockCount (P : Finset ℕ) (a : ℕ) := P.card/a

def rank (P : Finset ℕ) (z : P) : Fin P.card := (P.orderIsoOfFin rfl).symm z

def lo (a : ℕ) {m : ℕ} (j : Fin m) : ℕ := j.val*a

def hi (P : Finset ℕ) (a : ℕ) (j : Fin (blockCount P a)) : ℕ :=
  if j.val+1 = blockCount P a then P.card else (j.val+1)*a

def blockLabel (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (hPa : a ≤ P.card) (z : P) :
    Fin (blockCount P a) := ⟨min ((rank P z).val/a) (blockCount P a-1),by
      have hm : 0 < blockCount P a := Nat.div_pos hPa ha
      exact (Nat.min_le_right _ _).trans_lt (by omega)⟩

lemma hi_le (P : Finset ℕ) (a : ℕ) (j : Fin (blockCount P a)) : hi P a j ≤ P.card := by
  unfold hi
  split
  · exact le_rfl
  · exact (Nat.mul_le_mul_right a (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self _ _)

lemma width_bounds (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (j : Fin (blockCount P a)) :
    a ≤ hi P a j-lo a j ∧ hi P a j-lo a j < 2*a := by
  have hm := Nat.div_mul_le_self P.card a
  have hr := Nat.mod_lt P.card ha
  have hsum := Nat.mod_add_div P.card a
  unfold hi lo blockCount at *
  split
  next he =>
    have hx : P.card/a*a = j.val*a+a := by simpa [Nat.add_mul] using congrArg (fun k : ℕ => k*a) he.symm
    have hs : P.card = P.card%a + (j.val*a+a) := by
      rw [← hx,Nat.mul_comm (P.card/a) a]
      omega
    omega
  next he =>
    rw [Nat.add_mul,one_mul]
    omega

lemma blockLabel_iff (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (hPa : a ≤ P.card)
    (z : P) (j : Fin (blockCount P a)) :
    blockLabel P a ha hPa z = j ↔ lo a j ≤ (rank P z).val ∧ (rank P z).val < hi P a j := by
  have hj := j.isLt
  have hm : 0 < blockCount P a := Nat.div_pos hPa ha
  have hz := (rank P z).isLt
  rw [← Fin.val_inj]
  change min ((rank P z).val/a) (blockCount P a-1) = j.val ↔ _
  unfold hi lo
  by_cases hlast : j.val+1 = blockCount P a
  · rw [ite_eq_left hlast]
    have he : blockCount P a-1 = j.val := by omega
    rw [he]
    constructor
    · intro h
      have hdiv : j.val ≤ (rank P z).val/a := by omega
      exact ⟨(Nat.le_div_iff_mul_le ha).mp hdiv,hz⟩
    · intro h
      have hdiv := (Nat.le_div_iff_mul_le ha).mpr h.1
      omega
  · rw [ite_eq_right hlast]
    have hjlt : j.val < blockCount P a-1 := by omega
    constructor
    · intro h
      have he : (rank P z).val/a = j.val := by omega
      exact ⟨(Nat.le_div_iff_mul_le ha).mp (by omega),(Nat.div_lt_iff_lt_mul ha).mp (by omega)⟩
    · intro h
      have hl := (Nat.le_div_iff_mul_le ha).mpr h.1
      have hu := (Nat.div_lt_iff_lt_mul ha).mpr h.2
      omega

/-- Each actual label fiber is exactly an integer rank interval. -/
def blockIndexEquiv (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (hPa : a ≤ P.card)
    (j : Fin (blockCount P a)) :
    fiber (blockLabel P a ha hPa) j ≃ ↥(Ico (lo a j) (hi P a j)) where
  toFun z := ⟨(rank P z.1).val,mem_Ico.mpr ((blockLabel_iff P a ha hPa z.1 j).mp z.2)⟩
  invFun r :=
    let f : Fin P.card := ⟨r.val,((mem_Ico.mp r.2).2).trans_le (hi_le P a j)⟩
    let z := P.orderIsoOfFin rfl f
    ⟨z,(blockLabel_iff P a ha hPa z j).mpr (by
      unfold rank
      rw [OrderIso.symm_apply_apply]
      exact mem_Ico.mp r.2)⟩
  left_inv z := by
    apply Subtype.ext
    exact OrderIso.apply_symm_apply _ _
  right_inv r := by
    apply Subtype.ext
    change (rank P (P.orderIsoOfFin rfl ⟨r.val,_⟩)).val = r.val
    unfold rank
    rw [OrderIso.symm_apply_apply]

lemma block_card (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (hPa : a ≤ P.card)
    (j : Fin (blockCount P a)) :
    Fintype.card (fiber (blockLabel P a ha hPa) j) = hi P a j-lo a j := by
  rw [Fintype.card_congr (blockIndexEquiv P a ha hPa j),Fintype.card_coe,Nat.card_Ico]

def endpoint (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (j : Fin (blockCount P a)) : ℕ :=
  P.orderEmbOfFin rfl ⟨hi P a j-1,by
    have h := (width_bounds P a ha j).1
    have hh := hi_le P a j
    omega⟩

lemma block_endpoint_bound (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (hPa : a ≤ P.card)
    (j : Fin (blockCount P a)) (z : fiber (blockLabel P a ha hPa) j) :
    (z.1:ℕ) ≤ endpoint P a ha j := by
  have h := (blockLabel_iff P a ha hPa z.1 j).mp z.2
  have hrank : (rank P z.1).val ≤ hi P a j-1 := by omega
  have he : P.orderEmbOfFin rfl (rank P z.1) = z.1.val := by
    unfold rank
    rw [← coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]
  rw [← he]
  exact (P.orderEmbOfFin rfl).monotone hrank

lemma endpoint_count (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (j : Fin (blockCount P a)) :
    (P.filter fun z => z ≤ endpoint P a ha j).card = hi P a j := by
  have he : (P.filter fun z => z ≤ endpoint P a ha j) =
      (univ.filter fun r : Fin P.card => r.val < hi P a j).image (P.orderEmbOfFin rfl) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzP,hzM⟩ := mem_filter.mp hz
      let r := rank P ⟨z,hzP⟩
      have hval : P.orderEmbOfFin rfl r = z := by
        unfold r rank
        rw [← coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,?_⟩,hval⟩
      rw [← hval] at hzM
      unfold endpoint at hzM
      have hh := (P.orderEmbOfFin rfl).le_iff_le.mp hzM
      change r.val ≤ hi P a j-1 at hh
      have hp := (width_bounds P a ha j).1
      omega
    · intro hz
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
      apply mem_filter.mpr
      refine ⟨P.orderEmbOfFin_mem rfl r,?_⟩
      apply (P.orderEmbOfFin rfl).monotone
      have h := (mem_filter.mp hr).2
      change r.val ≤ hi P a j-1
      omega
  rw [he,card_image_of_injective _ (P.orderEmbOfFin rfl).injective,Fin.card_filter_val_lt,min_eq_right (hi_le P a j)]

lemma endpoint_count_cap (P : Finset ℕ) (a : ℕ) (ha : 0 < a) (j : Fin (blockCount P a)) :
    (P \ above P (endpoint P a ha j)).card ≤ 2*(j.val+1)*a := by
  have he : P \ above P (endpoint P a ha j) = P.filter fun z => z ≤ endpoint P a ha j := by
    ext z
    simp [above,not_lt]
    tauto
  rw [he,endpoint_count]
  have h := width_bounds P a ha j
  unfold lo at h
  have hb : hi P a j ≤ j.val*a+2*a := by omega
  nlinarith

end
end MultiplicationBudget.OriginalBlocks
