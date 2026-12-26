import FirstUpper019
import CF000.Final
import Mathlib.Tactic.IntervalCases

/-! Transfer the locus f = v = D = 0 of system 019 to the proved
system 000. The two layouts have different variable orders and different
word widths. The conversion moves each digit and restores the two rows
before the original change of generators. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
variable {K : Type} [Field K]

def old (i : ℕ) := BReflection.unpackSPoly 2502 (BReflection.System000.orig.getD i 0)
def liftPoint (z : ℕ → K) : ℕ → K
  | 0 => z 3
  | 1 => z 0
  | 2 => z 2
  | 3 => z 4
  | 4 => z 1
  | 5 => z 6
  | 6 => z 9
  | 7 => z 7
  | 8 => z 8
  | _ => 0

def tailKey : ℕ → ℕ → ℕ
  | 0,k => k
  | n+1,k => tailKey n k / 32

def prepend (k r : ℕ) := k%32+32*r

def widen (k : ℕ) :=
  (prepend (tailKey 1 k) (prepend (tailKey 4 k) (prepend (tailKey 2 k) (prepend (tailKey 0 k) (prepend (tailKey 3 k) (prepend 0 (prepend (tailKey 5 k) (prepend (tailKey 7 k) (prepend (tailKey 8 k) (prepend (tailKey 6 k) 0))))))))))

private theorem prepend_eval (z : ℕ → K) (n j k r : ℕ) :
    evalMKey z (n+1) j (prepend k r) =
      z j ^ (k%32) * evalMKey z n (j+1) r := by
  rw [evalMKey,prepend,Nat.add_mul_mod_self_left,Nat.mod_mod,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<32)),zero_add]

theorem widen_eval (z : ℕ → K) (k : ℕ) :
    evalMKey z 10 0 (widen k) = BReflection.evalMKey (liftPoint z) 9 0 k := by
  unfold widen
  repeat' rw [prepend_eval]
  change z 0 ^ (tailKey 1 k % 32) * (z 1 ^ (tailKey 4 k % 32) * (z 2 ^ (tailKey 2 k % 32) * (z 3 ^ (tailKey 0 k % 32) * (z 4 ^ (tailKey 3 k % 32) * ((z 5)^((0:ℕ)%32) * (z 6 ^ (tailKey 5 k % 32) * (z 7 ^ (tailKey 7 k % 32) * (z 8 ^ (tailKey 8 k % 32) * (z 9 ^ (tailKey 6 k % 32) * (1)))))))))) =
    z 3 ^ (tailKey 0 k % 32) * (z 0 ^ (tailKey 1 k % 32) * (z 2 ^ (tailKey 2 k % 32) * (z 4 ^ (tailKey 3 k % 32) * (z 1 ^ (tailKey 4 k % 32) * (z 6 ^ (tailKey 5 k % 32) * (z 9 ^ (tailKey 6 k % 32) * (z 7 ^ (tailKey 7 k % 32) * (z 8 ^ (tailKey 8 k % 32) * (1)))))))))
  rw [show (0:ℕ)%32=0 from rfl,pow_zero]
  ring

def moved (p : Terms) := p.map fun a => (widen a.1,a.2)
def sorted (p : Terms) := mergeAllMod 31 800 10 (p.map fun a => [a])
def converted (i : ℕ) := sorted (moved (old i))

theorem moved_eval (z : ℕ → K) :
    ∀ p : Terms, evalSPoly 10 z (moved p)=BReflection.evalSPoly 9 (liftPoint z) p
  | [] => rfl
  | (m,c)::p => by
    change (c:K)*evalMKey z 10 0 (widen m)+evalSPoly 10 z (moved p) =
      (c:K)*BReflection.evalMKey (liftPoint z) 9 0 m+BReflection.evalSPoly 9 (liftPoint z) p
    rw [widen_eval,moved_eval z p]

variable [CharP K 31]

theorem sorted_eval (z : ℕ → K) (p : Terms) :
    evalSPoly 10 z (sorted p)=evalSPoly 10 z p := by
  have hp : ((31:ℕ):K)=0 := CharP.cast_eq_zero K 31
  rw [sorted,evalSPoly_mergeAllMod hp]
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨m,c⟩ := a
    simp only [List.map_cons,List.sum_cons,evalSPoly,add_zero,ih]

theorem converted_eval (z : ℕ → K) (i : ℕ) :
    evalSPoly 10 z (converted i)=BReflection.evalSPoly 9 (liftPoint z) (old i) := by
  rw [converted,sorted_eval,moved_eval]

def adjusted7 := spolyMergeModAux 31 800 (raw 7) (mulTermFast 31 35184372088832 30 (raw 0))
def adjusted10 := spolyMergeModAux 31 800 (raw 10)
    (spolyMergeModAux 31 800 (mulTermFast 31 0 3 (raw 8)) (mulTermFast 31 0 3 (raw 9)))
private theorem convert0 : converted 0 = raw 0 := by decide +kernel
private theorem convert1 : converted 1 = [(1024,1)] := by decide +kernel
private theorem convert2 : converted 2 = [(1048576,1)] := by decide +kernel
private theorem convert3 : converted 3 = [(0,7),(1,4),(32,2),(1024,3),(32768,11),(1048576,3)] := by decide +kernel
private theorem convert4 : converted 4 = raw 4 := by decide +kernel
private theorem convert5 : converted 5 = raw 5 := by decide +kernel
private theorem convert6 : converted 6 = raw 6 := by decide +kernel
private theorem convert7 : converted 7 = adjusted7 := by decide +kernel
private theorem convert8 : converted 8 = raw 8 := by decide +kernel
private theorem convert9 : converted 9 = raw 9 := by decide +kernel
private theorem convert10 : converted 10 = adjusted10 := by decide +kernel

theorem adjusted7_eval (z : ℕ → K) :
    evalSPoly 10 z adjusted7 = row z 7-z 9*row z 0 := by
  have hp : ((31:ℕ):K)=0 := CharP.cast_eq_zero K 31
  rw [adjusted7,evalSPoly_mergeModAux hp,
      evalSPoly_mulTermFast hp 10 z (d1:=1) (d2:=8) (mc:=35184372088832)
        (by decide) (by decide) 30 (raw 0) (by decide +kernel)]
  have h : evalMKey z 10 0 35184372088832=z 9 := by norm_num [evalMKey]
  rw [h]
  norm_num at hp ⊢
  unfold row
  linear_combination z 9*evalSPoly 10 z (raw 0)*hp

theorem adjusted10_eval (z : ℕ → K) :
    evalSPoly 10 z adjusted10 = row z 10+3*row z 8+3*row z 9 := by
  have hp : ((31:ℕ):K)=0 := CharP.cast_eq_zero K 31
  rw [adjusted10,evalSPoly_mergeModAux hp,evalSPoly_mergeModAux hp,
      evalSPoly_mulTermFast hp 10 z (d1:=0) (d2:=8) (mc:=0)
        (by decide) (by decide) 3 (raw 8) (by decide +kernel),
      evalSPoly_mulTermFast hp 10 z (d1:=0) (d2:=8) (mc:=0)
        (by decide) (by decide) 3 (raw 9) (by decide +kernel),
      evalMKey_zero]
  norm_num [row,add_assoc]

theorem no_flat [Algebra (ZMod 31) K] (z : ℕ → K)
    (h : ∀ i, i<11 → row z i=0) (hf : z 2=0) (hv : z 4=0) (hd : D z=0) :
    False := by
  have ho : ∀ i, i<11 → BReflection.evalSPoly 9 (liftPoint z) (old i)=0 := by
    intro i hi
    rw [←converted_eval]
    interval_cases i
    · rw [convert0]; exact h 0 (by decide)
    · rw [convert1]; norm_num [evalSPoly,evalMKey,hf]
    · rw [convert2]; norm_num [evalSPoly,evalMKey,hv]
    · rw [convert3]
      unfold D at hd
      norm_num [evalSPoly,evalMKey]
      linear_combination hd - 5*hf - 5*hv
    · rw [convert4]; exact h 4 (by decide)
    · rw [convert5]; exact h 5 (by decide)
    · rw [convert6]; exact h 6 (by decide)
    · rw [convert7,adjusted7_eval,h 7 (by decide),h 0 (by decide),mul_zero,sub_zero]
    · rw [convert8]; exact h 8 (by decide)
    · rw [convert9]; exact h 9 (by decide)
    · rw [convert10,adjusted10_eval,h 10 (by decide),h 8 (by decide),h 9 (by decide),
        mul_zero,zero_add,zero_add]
  let e : MvPolynomial (Fin 9) (ZMod 31) →ₐ[ZMod 31] K :=
    MvPolynomial.aeval (fun j : Fin 9 => liftPoint z j.val)
  have hk : Ideal.span {g | ∃ r ∈ BReflection.System000.orig,
      g = BReflection.spolyToMvPoly 31 9 (BReflection.unpackSPoly 2502 r)} ≤
      RingHom.ker e.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have hl : BReflection.System000.orig.length=11 := by decide +kernel
    rw [List.getElem_eq_getD 0]
    change MvPolynomial.aeval (fun j : Fin 9 => liftPoint z j.val)
      (BReflection.spolyToMvPoly 31 9 (old i))=0
    rw [BReflection.aeval_spolyToMvPoly]
    exact ho i (by omega)
  have hz : e 1=0 := hk BReflection.System000.sys000_reflection_balanced_complete_ab10_unit_ideal
  rw [map_one] at hz
  exact one_ne_zero hz

theorem quadratic_pivot [Algebra (ZMod 31) K] (z : ℕ → K)
    (h : ∀ i, i<11 → row z i=0) :
    z 2≠0 ∨ z 4≠0 ∨ D z≠0 := by
  by_cases hf : z 2=0
  · by_cases hv : z 4=0
    · exact Or.inr (Or.inr (no_flat z h hf hv))
    exact Or.inr (Or.inl hv)
  exact Or.inl hf

#print axioms no_flat
#print axioms quadratic_pivot
#print axioms widen_eval
#print axioms converted_eval
#print axioms adjusted7_eval
#print axioms adjusted10_eval
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
