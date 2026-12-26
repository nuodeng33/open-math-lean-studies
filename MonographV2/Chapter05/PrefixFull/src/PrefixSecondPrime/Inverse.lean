import PrefixPhysicalRank
import PrefixRankRows
open MF25.DoubleOrbit.Chart Finset
namespace MF25.PrefixFreedom.SecondPrime
open MF25.ChapterSix.OpenRanks (du_super du_single_basis packed_zero major major_correct)
set_option maxRecDepth 10000
abbrev I (r : ℕ) := Fin (r+1)
variable {r : ℕ}
def coefR (raw : (I r) → ℕ) (k j : (I r)) : ℕ := (raw k >>> (9*j.val))%512
def modR (raw : (I r) → ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) (ZMod 257) := fun k j => (coefR raw k j : ZMod 257)
def beta (w : ℕ) : ℤ := 1024 * 2^w
def quotient (raw : (I r) → ℕ) (w : ℕ) (i j : (I r)) : ℤ :=
  (((raw i >>> ((w+1)*j.val)) % (2 * 2^w) : ℕ) : ℤ) - (2:ℤ)^w
def expected (q : (I r) → ℕ) (w : ℕ) (i j : (I r)) : ℤ :=
  (if i=j then 1 else 0) + 257 * quotient q w i j
def injInput (raw : (I r) → ℕ) (w : ℕ) (k : (I r)) : ℤ :=
  ∑ j : (I r), (beta w)^j.val * (coefR raw k j : ℤ)
def injOutput (q : (I r) → ℕ) (w : ℕ) (i : (I r)) : ℤ :=
  ∑ j : (I r), (beta w)^j.val * expected q w i j
theorem packed_inverse (e : Term (r+1)) (w : ℕ) (raw q : (I r) → ℕ)
    (cost : (major r 511 e).2 ≤ 2^w)
    (check : ∀ i : (I r), e.du (i.val:ℤ) (injInput raw w) = injOutput q w i) :
    Jac (ZMod 257) e * modR raw = 1 := by
  have hpow : (0:ℤ) < 2^w := by positivity
  have hk (i : (I r)) : |(i.val:ℤ)| ≤ (r:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hr (k j : (I r)) : |(coefR raw k j : ℤ)| ≤ (511:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have := Nat.mod_lt (raw k >>> (9*j.val)) (by decide : 0 < 512)
    unfold coefR; omega
  have qbd (i j : (I r)) : |quotient q w i j| ≤ (2:ℤ)^w := by
    have hm := Nat.mod_lt (q i >>> ((w+1)*j.val)) (show 0 < 2*2^w by positivity)
    have hm' : (((q i >>> ((w+1)*j.val)) % (2*2^w) : ℕ):ℤ) < 2*(2:ℤ)^w := by exact_mod_cast hm
    unfold quotient; rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg ((q i >>> ((w+1)*j.val)) % (2*2^w)) : (0:ℤ) ≤ _)]
  have ev (i j : (I r)) : e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) = expected q w i j := by
    let U := fun j : (I r) => e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) - expected q w i j
    have far (j : (I r)) : |U j| < beta w := by
      have hD := (major_correct e r 511 _ _ (hk i) (fun k => hr k j)).2
      have hC : (((major r 511 e).2:ℕ):ℤ) ≤ (2:ℤ)^w := by exact_mod_cast cost
      have he : |expected q w i j| ≤ 1+257*2^w := by
        unfold expected
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 257)]
        have ht := qbd i j
        split_ifs <;> simp only [abs_one,abs_zero] <;> linarith
      change |_ - _| < _
      apply lt_of_le_of_lt (abs_sub ..)
      unfold beta; linarith
    have hsum := check i
    unfold injInput injOutput at hsum
    rw [du_super e (i.val:ℤ) (fun j k => (coefR raw k j:ℤ)) (fun j => beta w ^ j.val)] at hsum
    have hp : ∑ j, U j * (beta w)^j.val = 0 := by
      simp only [U,sub_mul,Finset.sum_sub_distrib]; apply sub_eq_zero.mpr
      simpa only [mul_comm] using hsum
    exact sub_eq_zero.mp (packed_zero _ (by unfold beta; positivity) U far hp j)
  ext i j
  let h := congrArg (Int.castRingHom (ZMod 257)) (ev i j)
  rw [Term.du_map] at h
  simp only [map_natCast] at h
  calc
    _ = e.du (i.val : ZMod 257) (fun k => (coefR raw k j : ZMod 257)) := by
      rw [Matrix.mul_apply]
      exact (du_single_basis e (i.val : ZMod 257) (fun k => (coefR raw k j : ZMod 257))).symm
    _ = (Int.castRingHom (ZMod 257)) (expected q w i j) := h
    _ = _ := by
      have hp : (257 : ZMod 257) = 0 := by decide
      by_cases he : i=j <;> simp [expected,he,Matrix.one_apply,hp]


/-- The independent check at the second printed prime uses the
same selected columns, at the center determined by reduction modulo 257. -/
def ModularRanks (p : ℕ) {n : ℕ} (e : Term n) (h f s : ℕ) : Prop :=
  (Jac (ZMod p) e).rank=f ∧
   ((Jac (ZMod p) e).submatrix id (suffixIndex n h)).rank=s

theorem checked_ranks {p n : ℕ} (hp : Nat.Prime p) {e : Term n} {R : Matrix (Fin n) (Fin n) (ZMod p)}
    (h : ℕ) (inv : Jac (ZMod p) e * R=1) : ModularRanks p e h n (n-h) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have nz : (Jac (ZMod p) e).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det inv
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hl := Matrix.linearIndependent_cols_of_det_ne_zero nz
  have hin : Function.Injective (suffixIndex n h) := by
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  have small : LinearIndependent (ZMod p) ((Jac (ZMod p) e).submatrix id (suffixIndex n h)).col :=
    hl.comp _ hin
  exact ⟨(Matrix.vecMul_surjective_iff_rank_eq_card.mp hl.vecMul_surjective).trans
    (Fintype.card_fin n),(Matrix.vecMul_surjective_iff_rank_eq_card.mp small.vecMul_surjective).trans
    (Fintype.card_fin (n-h))⟩

abbrev PrimeRanks {n : ℕ} (e : Term n) (h f s : ℕ) := ModularRanks 257 e h f s

theorem prime_ranks {n : ℕ} {e : Term n} {R : Matrix (Fin n) (Fin n) (ZMod 257)}
    (h : ℕ) (inv : Jac (ZMod 257) e * R=1) : PrimeRanks e h n (n-h) :=
  checked_ranks (by norm_num) h inv

#print axioms packed_inverse
#print axioms prime_ranks
end MF25.PrefixFreedom.SecondPrime
