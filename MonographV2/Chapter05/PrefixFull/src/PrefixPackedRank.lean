import PackedCert
open MF25.DoubleOrbit.Chart Finset
namespace MF25.PrefixFreedom
open MF25.ChapterSix.OpenRanks (du_super du_single_basis packed_zero major major_correct)
set_option maxRecDepth 10000
abbrev I (r : ℕ) := Fin (r+1)
variable {r : ℕ}
def coefR (raw : (I r) → ℕ) (k j : (I r)) : ℕ := (raw k >>> (7*j.val))%128
def modR (raw : (I r) → ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) (ZMod 127) := fun k j => (coefR raw k j : ZMod 127)
def beta (w : ℕ) : ℤ := 512 * 2^w
def quotient (raw : (I r) → ℕ) (w : ℕ) (i j : (I r)) : ℤ :=
  (((raw i >>> ((w+1)*j.val)) % (2 * 2^w) : ℕ) : ℤ) - (2:ℤ)^w
def expected (q : (I r) → ℕ) (w : ℕ) (i j : (I r)) : ℤ :=
  (if i=j then 1 else 0) + 127 * quotient q w i j
def injInput (raw : (I r) → ℕ) (w : ℕ) (k : (I r)) : ℤ :=
  ∑ j : (I r), (beta w)^j.val * (coefR raw k j : ℤ)
def injOutput (q : (I r) → ℕ) (w : ℕ) (i : (I r)) : ℤ :=
  ∑ j : (I r), (beta w)^j.val * expected q w i j
theorem packed_inverse (e : Term (r+1)) (w : ℕ) (raw q : (I r) → ℕ)
    (cost : (major r 127 e).2 ≤ 2^w)
    (check : ∀ i : (I r), e.du (i.val:ℤ) (injInput raw w) = injOutput q w i) :
    Jac (ZMod 127) e * modR raw = 1 := by
  have hpow : (0:ℤ) < 2^w := by positivity
  have hk (i : (I r)) : |(i.val:ℤ)| ≤ (r:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hr (k j : (I r)) : |(coefR raw k j : ℤ)| ≤ (127:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have := Nat.mod_lt (raw k >>> (7*j.val)) (by decide : 0 < 128)
    unfold coefR; omega
  have qbd (i j : (I r)) : |quotient q w i j| ≤ (2:ℤ)^w := by
    have hm := Nat.mod_lt (q i >>> ((w+1)*j.val)) (show 0 < 2*2^w by positivity)
    have hm' : (((q i >>> ((w+1)*j.val)) % (2*2^w) : ℕ):ℤ) < 2*(2:ℤ)^w := by exact_mod_cast hm
    unfold quotient; rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg ((q i >>> ((w+1)*j.val)) % (2*2^w)) : (0:ℤ) ≤ _)]
  have ev (i j : (I r)) : e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) = expected q w i j := by
    let U := fun j : (I r) => e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) - expected q w i j
    have far (j : (I r)) : |U j| < beta w := by
      have hD := (major_correct e r 127 _ _ (hk i) (fun k => hr k j)).2
      have hC : (((major r 127 e).2:ℕ):ℤ) ≤ (2:ℤ)^w := by exact_mod_cast cost
      have he : |expected q w i j| ≤ 1+127*2^w := by
        unfold expected
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 127)]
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
  let h := congrArg (Int.castRingHom (ZMod 127)) (ev i j)
  rw [Term.du_map] at h
  simp only [map_natCast] at h
  calc
    _ = e.du (i.val : ZMod 127) (fun k => (coefR raw k j : ZMod 127)) := by
      rw [Matrix.mul_apply]
      exact (du_single_basis e (i.val : ZMod 127) (fun k => (coefR raw k j : ZMod 127))).symm
    _ = (Int.castRingHom (ZMod 127)) (expected q w i j) := h
    _ = _ := by
      have hp : (127 : ZMod 127) = 0 := by decide
      by_cases he : i=j <;> simp [expected,he,Matrix.one_apply,hp]

#print axioms packed_inverse
end MF25.PrefixFreedom
