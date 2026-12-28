module

public import PertRealPairs
public import PertPivot

@[expose] public section
namespace Perturbed.Tab
open Matrix Chapter10.SevenMarkRationalCertificate
open StructureCompetition.SevenMarks
noncomputable section
abbrev IX := Fin 45
def Kq : Matrix IX (Fin 2) ℚ := fun i j => entry kernelCols i j
def Eq : Matrix IX (Fin 2) ℚ := fun i j => if i.val=43+j.val then 1 else 0
def Nq : Matrix (Fin 6) IX ℚ := fun i j => entry normalCoef i j
def Aq : Matrix (Fin 6) (Fin 2) ℚ := fun i j => entry reduced i j
private theorem fold_range (f : ℕ → ℚ) (n : ℕ) :
    (List.range n).foldl (fun s k => s + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]; rfl

theorem pivot_columns : rationalPivot * Kq = Eq := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 45, entry top i k * entry kernelCols k j) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => entry top i k * entry kernelCols k j)]
  rw [← fold_range]
  exact kernelCorrect i j

theorem normal_columns : Nq * Kq = Aq := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 45, entry normalCoef i k * entry kernelCols k j) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => entry normalCoef i k * entry kernelCols k j)]
  rw [← fold_range]
  exact rowsCorrect i j


def P := (Rat.castHom ℝ).mapMatrix rationalPivot
def K := Kq.map (Rat.castHom ℝ)
def E : Matrix IX (Fin 2) ℝ := fun i j => if i.val = 43+j.val then 1 else 0
def N := Nq.map (Rat.castHom ℝ)
def Ar := Aq.map (Rat.castHom ℝ)
theorem PK : P*K=E := by
  change rationalPivot.map (Rat.castHom ℝ) * Kq.map (Rat.castHom ℝ) = _
  rw [←Matrix.map_mul (f:=Rat.castHom ℝ),pivot_columns]
  ext i j; change ((if i.val=43+j.val then 1 else 0 : ℚ):ℝ) = _
  split <;> simp_all [E]
theorem NK : N*K=Ar := by
  unfold N K Ar
  rw [←Matrix.map_mul (f:=Rat.castHom ℝ),normal_columns]
theorem detP : P.det≠0 := by
  unfold P; rw [←RingHom.map_det];exact Rat.cast_ne_zero.mpr rationalPivot_det_ne_zero
def mix {m : Type} (x : ℝ) (A : Matrix (Fin 6) m ℝ) : m → ℝ :=
  (A 0 + x • (A 1 + x • A 2)) + (-(Bridge.J x/Bridge.den x)) • (A 3 + x • (A 4 + x • A 5))
theorem mix_coord (x : ℝ) (j : Fin 2) :
    mix x Ar j=Bridge.redNormal j.val x := by
  change _ = Bridge.trow 0 j.val x - (Bridge.J x/Bridge.den x)*Bridge.trow 3 j.val x
  unfold mix Ar Aq Bridge.trow
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]
  rfl
theorem NKrow (i : Fin 6) : (N i) ᵥ* K = Ar i := congrFun NK i
theorem mixK (x : ℝ) : mix x N ᵥ* K = mix x Ar := by
  simp only [mix,Matrix.add_vecMul,Matrix.smul_vecMul,NKrow]
def stackPair (i j : ℝ) : Matrix IX IX ℝ := fun k l =>
  if k.val < 43 then P k l else if k.val=43 then mix i N l else mix j N l
theorem stackPair_kernel (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (hne : i ≠ j) (w : IX → ℝ)
    (hz : stackPair i j *ᵥ w = 0) : w = 0 := by
  let v : Fin 2 → ℝ := fun k => (P *ᵥ w) ⟨43+k.val,by omega⟩
  have htop (k : IX) (hk : k.val < 43) : (P *ᵥ w) k = 0 := by
    have h := congrFun hz k
    simpa [Matrix.mulVec, dotProduct, stackPair, hk] using h
  have hq : P *ᵥ w = E *ᵥ v := by
    funext k
    simp only [Matrix.mulVec, dotProduct, E, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.add_zero, Nat.reduceAdd]
    by_cases h : k.val < 43
    · have h1 : k.val ≠ 43 := by omega
      have h2 : k.val ≠ 44 := by omega
      have ht : ∑ x : IX, P k x * w x = 0 := htop k h
      simp [h1, h2, ht]
    · have h1 : k.val = 43 ∨ k.val = 44 := by omega
      rcases h1 with h1 | h1
      · have he : k = (43 : IX) := Fin.ext h1
        rw [he]
        simp [v, Matrix.mulVec, dotProduct]
      · have he : k = (44 : IX) := Fin.ext h1
        rw [he]
        simp [v, Matrix.mulVec, dotProduct]
  have w_eq : w = K *ᵥ v := by
    apply Matrix.mulVec_injective_of_det_ne_zero detP
    rw [Matrix.mulVec_mulVec, PK]
    exact hq
  have hi : mix i N ⬝ᵥ w = 0 := by
    have h := congrFun hz (43 : IX)
    simpa [Matrix.mulVec,stackPair] using h
  have hj : mix j N ⬝ᵥ w = 0 := by
    have h := congrFun hz (44 : IX)
    simpa [Matrix.mulVec,stackPair] using h
  rw [w_eq,Matrix.dotProduct_mulVec,mixK] at hi hj
  have hi' : mix i Ar 0 * v 0 + mix i Ar 1 * v 1 = 0 := by
    simpa [dotProduct,Fin.sum_univ_two] using hi
  have hj' : mix j Ar 0 * v 0 + mix j Ar 1 * v 1 = 0 := by
    simpa [dotProduct,Fin.sum_univ_two] using hj
  have hd : mix i Ar 0 * mix j Ar 1 - mix j Ar 0 * mix i Ar 1 ≠ 0 := by
    simp only [mix_coord,Fin.val_zero,Fin.val_one]
    rw [mul_comm (Bridge.redNormal 0 j) (Bridge.redNormal 1 i)]
    exact Bridge.projected_pair_nonzero ri rj hne
  have hv0 : v 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination mix j Ar 1 * hi' - mix i Ar 1 * hj'
  have hv1 : v 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination mix i Ar 0 * hj' - mix j Ar 0 * hi'
  have hv : v = 0 := by
    funext k
    fin_cases k
    · exact hv0
    · exact hv1
  rw [w_eq, hv, Matrix.mulVec_zero]


theorem detStack {i j : ℝ} (ri : Example.R true i=0) (rj : Example.R true j=0) (hne : i≠j) :
    (stackPair i j).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=stackPair i j)).mpr h
  exact hv (stackPair_kernel i j ri rj hne v hz)
#print axioms detStack
end
end Perturbed.Tab
