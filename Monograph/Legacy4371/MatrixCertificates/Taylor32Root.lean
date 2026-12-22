module

public import MatrixCertificates.Taylor32Target
public import MatrixCertificates.Degree30Membership

@[expose] public section

namespace MultiplicationBudget.Taylor32
open Polynomial Degree30
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def rootRat : List ℚ := [(-168607107156363890485 / 4038858263648368852992),(-877746020838175741 / 15776790092376440832),(-1632568546521545 / 32462531054272512),(-98963895857695 / 4565043429507072),(89822675013445 / 3043362286338048),(6393326509 / 65229815808),(1388725983625 / 7925422620672),(1728377999 / 6879707136),(17440472435 / 55037657088),(52387613 / 143327232),(9408097 / 23887872),(50003 / 124416),(32767 / 82944),(155 / 432),(31 / 72),0,1]
private def castList (l : List ℚ) := l.map ((↑) : ℚ → ℝ)
private theorem cast_add (a b : List ℚ) : castList (padd a b) = padd (castList a) (castList b) := by
  induction a generalizing b with
  | nil => simp [castList,padd]
  | cons v l ih => cases b with
    | nil => simp [castList,padd]
    | cons w u => simp only [padd,castList,List.map_cons,Rat.cast_add]; exact congrArg _ (ih u)
private theorem cast_scale (v : ℚ) (l : List ℚ) : castList (pscale v l) = pscale (v:ℝ) (castList l) := by
  simp [castList,pscale,List.map_map,Function.comp_def]
private theorem cast_mul (a b : List ℚ) : castList (pmul a b) = pmul (castList a) (castList b) := by
  induction a with
  | nil => simp [castList,pmul]
  | cons v l ih =>
    rw [pmul,cast_add,cast_scale]
    have h0 : castList (0 :: pmul l b) = (0:ℝ) :: castList (pmul l b) := by simp [castList]
    have hc : castList (v::l) = (v:ℝ) :: castList l := rfl
    rw [hc,pmul,h0,ih]
private theorem cast_idx (l : List ℚ) (i : ℕ) :
    (castList l)[i]?.getD 0 = ((l[i]?.getD 0 : ℚ):ℝ) := by
  induction l generalizing i with
  | nil => simp [castList]
  | cons v l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def candidateRoot := readPoly (castList rootRat)
private def squareRat := pmul rootRat rootRat
private theorem square_coeff (i : ℕ) :
    (candidateRoot^2).coeff i = ((squareRat[i]?.getD 0 : ℚ):ℝ) := by
  rw [candidateRoot,pow_two,←read_mul,←cast_mul,read_coeff,cast_idx]; rfl
private theorem root_at16 : candidateRoot.coeff 16 = 1 := by
  rw [candidateRoot,read_coeff,cast_idx]
  exact_mod_cast (by decide +kernel : rootRat[16]?.getD 0 = 1)
private theorem high_match : ∀ i : Fin 33, 16 ≤ i.val → coeffQ i.val = squareRat[i.val]?.getD 0 := by decide +kernel
private theorem mismatch : coeffQ 15 ≠ squareRat[15]?.getD 0 := by decide +kernel

/-- The normalized Taylor polynomial has a nonzero degree-fifteen error
after the unique choice of its monic polynomial square root at infinity. -/
theorem no_square_error_le_fourteen (s : ℝ[X]) (hm : s.Monic) (hd : s.natDegree=16) :
    ¬ (normalized-s^2).natDegree ≤ 14 := by
  have hb : (normalized-candidateRoot^2).natDegree ≤ 15 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_sub,square_coeff]
    by_cases h : k < 33
    · rw [normalized_coeff, high_match ⟨k,h⟩ (show 16 ≤ k from hk),sub_self]
    · have hk' : normalized.natDegree < k := lt_of_le_of_lt normalized_degree (by omega)
      have hlen : squareRat.length = 33 := by decide +kernel
      rw [coeff_eq_zero_of_natDegree_lt hk', List.getElem?_eq_none (by omega : squareRat.length ≤ k)]
      simp
  intro he
  by_cases h : s=candidateRoot
  · rw [h] at he
    have hh := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt he (by decide : 14<15))
    rw [coeff_sub,normalized_coeff,square_coeff,sub_eq_zero] at hh
    exact mismatch (by exact_mod_cast hh)
  · have hs : s.coeff 16 = 1 := by rw [←hd]; exact hm.coeff_natDegree
    have nz : (s+candidateRoot).coeff 16 ≠ 0 := by rw [coeff_add,hs,root_at16]; norm_num
    have nzp : s+candidateRoot≠0 := by intro eq; exact nz (by rw [eq,coeff_zero])
    have l := le_natDegree_of_ne_zero nz
    have upper : ((s-candidateRoot)*(s+candidateRoot)).natDegree ≤ 15 := by
      rw [show (s-candidateRoot)*(s+candidateRoot)=(normalized-candidateRoot^2)-(normalized-s^2) by ring]
      exact (natDegree_sub_le ..).trans (max_le hb (he.trans (by decide)))
    rw [natDegree_mul (sub_ne_zero.mpr h) nzp] at upper
    omega

#print axioms no_square_error_le_fourteen
end
end MultiplicationBudget.Taylor32
