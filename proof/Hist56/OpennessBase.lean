module
public import Mathlib.Algebra.Group.ForwardDiff
public import RankBridge
public import PackedCert

@[expose] public section

-- ForwardDiffOriginal.lean
section
-- The source agrees byte for byte with pinned Mathlib.
end

-- PivotKernel.lean
section
open MF25.DoubleOrbit.Chart Polynomial Filter Set Finset
open scoped Topology fwdDiff
namespace MF25.ChapterSix.OpenRanks
noncomputable section
def fd {R : Type*} [CommRing R] (e : Term 57) (x0 : Fin 57 → R) (d : ℕ) : R :=
  ∑ k ∈ range (d+1), (((-1:ℤ)^(d-k)*d.choose k : ℤ) : R) * e.ev (k:R) x0
theorem fd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (e : Term 57) (d : ℕ) :
    f (fd e (0 : Fin 57 → R) d) = fd e (0 : Fin 57 → S) d := by
  simp [fd, Term.ev_map, map_sum]
  rfl
theorem fd_real_eq (e : Term 57) (d : ℕ) (z : E) :
    fd e z d = Δ_[(1:ℝ)]^[d] (fun x => e.ev x z) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [fd,zsmul_eq_mul]
theorem exact_degree_guard {e : Term 57} {p : Polynomial ℝ} {d : ℕ}
    (literal : ∀ x, e.ev x (0:E) = p.eval x)
    (hcap : p.natDegree ≤ d) (h : fd e (0 : Fin 57 → ZMod 101) d ≠ 0) :
    p.natDegree = d := by
  apply le_antisymm hcap
  apply le_of_not_gt
  intro bad
  have hr : fd e (0:E) d = 0 := by
    rw [fd_real_eq, funext literal, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt bad]; rfl
  have hi : fd e (0 : Fin 57 → ℤ) d = 0 := by
    rw [← fd_map (Int.castRingHom ℝ) e d] at hr
    exact Int.cast_injective (α:=ℝ) (hr.trans (Int.cast_zero).symm)
  apply h
  rw [← fd_map (Int.castRingHom (ZMod 101)) e d, hi, map_zero]
theorem guard_nhds {e : Term 57} {p : E → Polynomial ℝ} {d : ℕ}
    (literal : ∀ z x, e.ev x z = (p z).eval x)
    (hcap : ∀ z, (p z).natDegree ≤ d) (h : fd e (0 : Fin 57 → ZMod 101) d ≠ 0) :
    {z : E | (p z).natDegree = d} ∈ 𝓝 0 := by
  have ha : ContinuousAt (fun z : E => fd e z d) 0 := by
    unfold fd
    classical
    have hc (k : ℕ) : ContinuousAt (fun z : E => e.ev (k:ℝ) z) 0 := (e.analytic _).continuousAt
    have finite (s : Finset ℕ) : ContinuousAt
        (fun z : E => ∑ k ∈ s, (((-1:ℤ)^(d-k)*d.choose k : ℤ) : ℝ) * e.ev (k:ℝ) z) 0 := by
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | @insert a s hnot ih =>
        simp only [Finset.sum_insert hnot]
        exact (continuousAt_const.mul (hc a)).add ih
    exact finite _
  have hn : fd e (0:E) d ≠ 0 := by
    intro hr
    rw [← fd_map (Int.castRingHom ℝ) e d] at hr
    have hi := Int.cast_injective (α:=ℝ) (hr.trans (Int.cast_zero).symm)
    apply h
    rw [← fd_map (Int.castRingHom (ZMod 101)) e d,hi,map_zero]
  filter_upwards [ha.eventually_ne hn] with z hz
  apply le_antisymm (hcap z)
  apply le_of_not_gt
  intro bad
  apply hz
  rw [fd_real_eq,funext (literal z),Polynomial.fwdDiff_iter_eq_zero_of_degree_lt bad]; rfl
#print axioms guard_nhds
end
end MF25.ChapterSix.OpenRanks
end

-- PackedRank.lean
section
open MF25.DoubleOrbit.Chart Finset
namespace MF25.ChapterSix.OpenRanks
set_option maxRecDepth 10000
abbrev I := Fin 57
def coefR (raw : I → ℕ) (k j : I) : ℕ := (raw k >>> (7*j.val))%128
def modR (raw : I → ℕ) : Matrix (Fin 57) (Fin 57) (ZMod 101) := fun k j => (coefR raw k j : ZMod 101)
def beta (w : ℕ) : ℤ := 512 * 2^w
def quotient (raw : I → ℕ) (w : ℕ) (i j : I) : ℤ :=
  (((raw i >>> ((w+1)*j.val)) % (2 * 2^w) : ℕ) : ℤ) - (2:ℤ)^w
def expected (q : I → ℕ) (w : ℕ) (i j : I) : ℤ :=
  (if i=j then 1 else 0) + 101 * quotient q w i j
def injInput (raw : I → ℕ) (w : ℕ) (k : I) : ℤ :=
  ∑ j : I, (beta w)^j.val * (coefR raw k j : ℤ)
def injOutput (q : I → ℕ) (w : ℕ) (i : I) : ℤ :=
  ∑ j : I, (beta w)^j.val * expected q w i j
theorem packed_inverse (e : Term 57) (w : ℕ) (raw q : I → ℕ)
    (cost : (major 56 127 e).2 ≤ 2^w)
    (check : ∀ i : I, e.du (i.val:ℤ) (injInput raw w) = injOutput q w i) :
    Jac (ZMod 101) e * modR raw = 1 := by
  have hpow : (0:ℤ) < 2^w := by positivity
  have hk (i : I) : |(i.val:ℤ)| ≤ (56:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hr (k j : I) : |(coefR raw k j : ℤ)| ≤ (127:ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have := Nat.mod_lt (raw k >>> (7*j.val)) (by decide : 0 < 128)
    unfold coefR; omega
  have qbd (i j : I) : |quotient q w i j| ≤ (2:ℤ)^w := by
    have hm := Nat.mod_lt (q i >>> ((w+1)*j.val)) (show 0 < 2*2^w by positivity)
    have hm' : (((q i >>> ((w+1)*j.val)) % (2*2^w) : ℕ):ℤ) < 2*(2:ℤ)^w := by exact_mod_cast hm
    unfold quotient; rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg ((q i >>> ((w+1)*j.val)) % (2*2^w)) : (0:ℤ) ≤ _)]
  have ev (i j : I) : e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) = expected q w i j := by
    let U := fun j : I => e.du (i.val:ℤ) (fun k => (coefR raw k j:ℤ)) - expected q w i j
    have far (j : I) : |U j| < beta w := by
      have hD := (major_correct e 56 127 _ _ (hk i) (fun k => hr k j)).2
      have hC : (((major 56 127 e).2:ℕ):ℤ) ≤ (2:ℤ)^w := by exact_mod_cast cost
      have he : |expected q w i j| ≤ 1+101*2^w := by
        unfold expected
        apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 101)]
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
  let h := congrArg (Int.castRingHom (ZMod 101)) (ev i j)
  rw [Term.du_map] at h
  simp only [map_natCast] at h
  calc
    _ = e.du (i.val : ZMod 101) (fun k => (coefR raw k j : ZMod 101)) := by
      rw [Matrix.mul_apply]
      exact (du_single_basis e (i.val : ZMod 101) (fun k => (coefR raw k j : ZMod 101))).symm
    _ = (Int.castRingHom (ZMod 101)) (expected q w i j) := h
    _ = _ := by
      have hp : (101 : ZMod 101) = 0 := by decide
      by_cases he : i=j <;> simp [expected,he,Matrix.one_apply,hp]

#print axioms packed_inverse
end MF25.ChapterSix.OpenRanks
end
