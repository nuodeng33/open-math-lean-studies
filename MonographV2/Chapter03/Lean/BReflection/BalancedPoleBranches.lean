module

public import BReflection.BalancedPoleModel
public import BReflection.KroneckerTree
public import BReflection.GaussModCoprime
public import Mathlib.Tactic.LinearCombination

/-! Characteristic-zero closure of Branches 1, 2, 3 of `check_balanced_pole.py`
and triangular `(u, x, g, t)` elimination to the `BlockTree` polynomials `treeS0..treeS3`
with zero multi-word `OfNat F` symbolic ring expansions. -/
@[expose] public section
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 64000
namespace MultiplicationBudget.BReflection
open Polynomial MultiplicationBudget.BReflection.Kronecker
open scoped BigOperators

instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def coeffFlat (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, c) :: rest => (if k == n then c else 0) + coeffFlat n rest

lemma coeff_toUniFlat (n : ℕ) (L : List (ℕ × ℕ)) :
    (toUniFlat L).coeff n = coeffFlat n L := by
  induction L with
  | nil => simp [toUniFlat, coeffFlat]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [toUniFlat, coeffFlat, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
    split_ifs with h
    · have h' : k = n := beq_iff_eq.mp h; simp [h']
    · have h' : k ≠ n := fun he => h (beq_iff_eq.mpr he); simp [h']

def checkModBezout101 (B fuel D : ℕ)
    (Pp Pn Pm Qp Qn Qm Am Bm : List (ℕ × ℕ)) : Bool :=
  sortedFrom 0 Pp && sortedFrom 0 Pn && sortedFrom 0 Pm &&
  sortedFrom 0 Qp && sortedFrom 0 Qn && sortedFrom 0 Qm &&
  sortedFrom 0 Am && sortedFrom 0 Bm &&
  degLeFlat D Pp && degLeFlat D Pn && degLeFlat D Pm &&
  decide ((coeffFlat D Pm) % 101 ≠ 0) &&
  Nat.ble (evalOneFlat Pp 0 + 1) B &&
  Nat.ble (evalOneFlat Pn 0 + evalOneFlat Pm 0 + 1) B &&
  Nat.ble (evalOneFlat Qp 0 + 1) B &&
  Nat.ble (evalOneFlat Qn 0 + evalOneFlat Qm 0 + 1) B &&
  Nat.ble (evalOneFlat Am 0 * evalOneFlat Pm 0 + evalOneFlat Bm 0 * evalOneFlat Qm 0 + 1) B &&
  Nat.ble 2 B &&
  modDigitsEq B 101 fuel (evalKron B Pp) (Nat.add (evalKron B Pn) (evalKron B Pm)) &&
  modDigitsEq B 101 fuel (evalKron B Qp) (Nat.add (evalKron B Qn) (evalKron B Qm)) &&
  modDigitsEq B 101 fuel
    (Nat.add (Nat.mul (evalKron B Am) (evalKron B Pm)) (Nat.mul (evalKron B Bm) (evalKron B Qm))) 1

theorem no_common_root_sparse_mod101 {B fuel D : ℕ}
    {Pp Pn Pm Qp Qn Qm Am Bm : List (ℕ × ℕ)}
    (hc : checkModBezout101 B fuel D Pp Pn Pm Qp Qn Qm Am Bm = true)
    {E : Type*} [Field E] [CharZero E] (x : E)
    (hPx : (((toUniFlat Pp).map (Nat.castRingHom ℤ) -
             (toUniFlat Pn).map (Nat.castRingHom ℤ)).map (Int.castRingHom E)).eval x = 0)
    (hQx : (((toUniFlat Qp).map (Nat.castRingHom ℤ) -
             (toUniFlat Qn).map (Nat.castRingHom ℤ)).map (Int.castRingHom E)).eval x = 0) :
    False := by
  dsimp only [checkModBezout101] at hc
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, Nat.ble_eq] at hc
  obtain ⟨hsPp, hsPn, hsPm, hsQp, hsQn, hsQm, hsAm, hsBm,
    hdPp, hdPn, hdPm, hlcPm,
    hbPp, hbPnm, hbQp, hbQnm, hbBez, hb2,
    hmP, hmQ, hmBez⟩ := hc
  let P : ℤ[X] := (toUniFlat Pp).map (Nat.castRingHom ℤ) - (toUniFlat Pn).map (Nat.castRingHom ℤ)
  let Q : ℤ[X] := (toUniFlat Qp).map (Nat.castRingHom ℤ) - (toUniFlat Qn).map (Nat.castRingHom ℤ)
  have hP_deg_le : P.natDegree ≤ D := natDegree_intPoly_of_degLeFlat D Pp Pn hdPp hdPn
  have hP_mod_nat : (toUniFlat Pp).map (Nat.castRingHom (ZMod 101)) =
      (toUniFlat Pn + toUniFlat Pm).map (Nat.castRingHom (ZMod 101)) := by
    apply poly_mod_eq_of_modDigitsEq (B := B) (fuel := fuel)
    · rw [← evalOneFlat_zero]; omega
    · rw [Polynomial.eval_add, ← evalOneFlat_zero, ← evalOneFlat_zero]; omega
    · rw [← evalKron_eq B Pp hsPp, Polynomial.eval_add, ← evalKron_eq B Pn hsPn, ← evalKron_eq B Pm hsPm]
      exact hmP
  have hQ_mod_nat : (toUniFlat Qp).map (Nat.castRingHom (ZMod 101)) =
      (toUniFlat Qn + toUniFlat Qm).map (Nat.castRingHom (ZMod 101)) := by
    apply poly_mod_eq_of_modDigitsEq (B := B) (fuel := fuel)
    · rw [← evalOneFlat_zero]; omega
    · rw [Polynomial.eval_add, ← evalOneFlat_zero, ← evalOneFlat_zero]; omega
    · rw [← evalKron_eq B Qp hsQp, Polynomial.eval_add, ← evalKron_eq B Qn hsQn, ← evalKron_eq B Qm hsQm]
      exact hmQ
  have hcast_comp : (Int.castRingHom (ZMod 101)).comp (Nat.castRingHom ℤ) = Nat.castRingHom (ZMod 101) := by
    ext n; simp
  have hP_map : P.map (Int.castRingHom (ZMod 101)) = (toUniFlat Pm).map (Nat.castRingHom (ZMod 101)) := by
    dsimp only [P]
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast_comp, hP_mod_nat, Polynomial.map_add]
    ring
  have hQ_map : Q.map (Int.castRingHom (ZMod 101)) = (toUniFlat Qm).map (Nat.castRingHom (ZMod 101)) := by
    dsimp only [Q]
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast_comp, hQ_mod_nat, Polynomial.map_add]
    ring
  let Pbar := (toUniFlat Pm).map (Nat.castRingHom (ZMod 101))
  let Qbar := (toUniFlat Qm).map (Nat.castRingHom (ZMod 101))
  have hPbar_coeffD : Pbar.coeff D ≠ 0 := by
    dsimp only [Pbar]
    rw [Polynomial.coeff_map, Nat.coe_castRingHom, coeff_toUniFlat]
    intro hz
    exact hlcPm ((ZMod.natCast_eq_zero_iff _ 101).mp hz |>.elim fun k hk => by omega)
  have hPbar_ne : P.map (Int.castRingHom (ZMod 101)) ≠ 0 := by
    rw [hP_map]; intro h0; apply hPbar_coeffD; dsimp [Pbar]; rw [h0, Polynomial.coeff_zero]
  have hPbar_deg : (P.map (Int.castRingHom (ZMod 101))).natDegree = D := by
    rw [hP_map]
    exact le_antisymm (natDegree_map_toUniFlat_le D Pm hdPm) (Polynomial.le_natDegree_of_ne_zero hPbar_coeffD)
  let A := (toUniFlat Am).map (Nat.castRingHom (ZMod 101))
  let B_p := (toUniFlat Bm).map (Nat.castRingHom (ZMod 101))
  have hbez_nat : (toUniFlat Am * toUniFlat Pm + toUniFlat Bm * toUniFlat Qm).map (Nat.castRingHom (ZMod 101)) =
      (Polynomial.monomial 0 1).map (Nat.castRingHom (ZMod 101)) := by
    apply poly_mod_eq_of_modDigitsEq (B := B) (fuel := fuel)
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, ← evalOneFlat_zero]; omega
    · simp only [Polynomial.eval_monomial, one_pow, mul_one]; omega
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_monomial, pow_zero, mul_one,
        ← evalKron_eq B Am hsAm, ← evalKron_eq B Pm hsPm, ← evalKron_eq B Bm hsBm, ← evalKron_eq B Qm hsQm]
      exact hmBez
  have hbez : A * P.map (Int.castRingHom (ZMod 101)) + B_p * Q.map (Int.castRingHom (ZMod 101)) = 1 := by
    rw [hP_map, hQ_map]
    simpa [A, B_p, Pbar, Qbar] using hbez_nat
  exact int_poly_no_common_charZero_root_of_deg_and_mod_bezout P Q hP_deg_le hPbar_ne hPbar_deg A B_p hbez x hPx hQx

def b1_Pp : List (ℕ × ℕ) := [(0, 0x1425), (1, 0x1ab80), (3, 0x320dc), (5, 0x1068)]
def b1_Pn : List (ℕ × ℕ) := [(2, 0x4d896), (4, 0x9600)]
def b1_Pm : List (ℕ × ℕ) := [(0, 6), (1, 57), (2, 55), (3, 91), (4, 81), (5, 59)]
def b1_Qp : List (ℕ × ℕ) := [(0, 0x3033), (2, 0x70da5), (4, 0x410a), (5, 0xbb8)]
def b1_Qn : List (ℕ × ℕ) := [(1, 0x6e8a7), (3, 0x3b24a)]
def b1_Qm : List (ℕ × ℕ) := [(0, 17), (1, 8), (2, 69), (3, 49), (4, 86), (5, 71)]
def b1_Am : List (ℕ × ℕ) := [(0, 72), (1, 46), (2, 20), (3, 70), (4, 57)]
def b1_Bm : List (ℕ × ℕ) := [(0, 40), (1, 80), (2, 89), (3, 15), (4, 1)]

lemma b1_cert : checkModBezout101 (2 ^ 64) 22 5
    b1_Pp b1_Pn b1_Pm b1_Qp b1_Qn b1_Qm b1_Am b1_Bm = true := by
  decide +kernel

lemma guards_f0 {F : Type*} [Field F] [CharZero F]
    {B d g t x u : F} (hB : B ≠ 0) (h3 : cornerNum3 B d 0 g t x u = 0) :
    2 * d - 9 ≠ 0 ∧ 30 * d ^ 2 - 50 * d - 3 ≠ 0 ∧
      5 * (2 * d - 9) * B + (30 * d ^ 2 - 50 * d - 3) = 0 := by
  have hpiv : 5 * (2 * d - 9) * B + (30 * d ^ 2 - 50 * d - 3) = 0 := by
    have h3' : (-12 : F) * (5 * (2 * d - 9) * B + (30 * d ^ 2 - 50 * d - 3)) = 0 := by
      unfold cornerNum3 at h3; linear_combination h3
    exact (mul_eq_zero.mp h3').resolve_left (by norm_num)
  have hd9 : 2 * d - 9 ≠ 0 := by
    intro h0
    have h1518 : (1518 : F) = 0 := by
      linear_combination 4 * hpiv - (20 * B + 60 * d + 170) * h0
    exact (by norm_num : (1518 : F) ≠ 0) h1518
  have hnum : 30 * d ^ 2 - 50 * d - 3 ≠ 0 := by
    intro hn0
    rw [hn0, add_zero] at hpiv
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd9) hB hpiv
  exact ⟨hd9, hnum, hpiv⟩

theorem branch1_impossible {F : Type*} [Field F] [CharZero F]
    {B d t x u : F} (hB : B ≠ 0)
    (h0 : cornerNum0 B d 0 0 t x u = 0)
    (h1 : cornerNum1 B d 0 0 t x u = 0)
    (h3 : cornerNum3 B d 0 0 t x u = 0) : False := by
  obtain ⟨_, _, hpiv⟩ := guards_f0 hB h3
  let q0 : F := -((3300 : F) * B * d) + (14850 : F) * B + (1800 : F) * d ^ 3 + -((14400 : F) * d ^ 2) + (61500 : F) * d + -((23940 : F))
  let q1 : F := -((660 : F) * B * d) + (2970 : F) * B + -((13620 : F) * d ^ 2) + (95300 : F) * d + -((127998 : F))
  have hP0_raw : (-10 : F) * ((4200 : F) * d ^ 5 + -((38400 : F) * d ^ 4) + (205020 : F) * d ^ 3 + -((317590 : F) * d ^ 2) + (109440 : F) * d + (5157 : F)) = 0 := by
    unfold cornerNum0 at h0; linear_combination (5 * (2 * d - 9)) ^ 2 * h0 - q0 * hpiv
  have hP1_raw : (4 : F) * ((3000 : F) * d ^ 5 + (16650 : F) * d ^ 4 + -((242250 : F) * d ^ 3) + (462245 : F) * d ^ 2 + -((452775 : F) * d) + (12339 : F)) = 0 := by
    unfold cornerNum1 at h1; linear_combination (5 * (2 * d - 9)) ^ 2 * h1 - q1 * hpiv
  have hP0 : (((toUniFlat b1_Pp).map (Nat.castRingHom ℤ) -
      (toUniFlat b1_Pn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval d = 0 := by
    have h0' := (mul_eq_zero.mp hP0_raw).resolve_left (by norm_num)
    simp only [b1_Pp, b1_Pn, toUniFlat, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_monomial,
      Polynomial.map_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_monomial,
      Polynomial.eval_zero, Int.coe_castRingHom, Nat.coe_castRingHom, Int.cast_natCast]
    linear_combination h0'
  have hP1 : (((toUniFlat b1_Qp).map (Nat.castRingHom ℤ) -
      (toUniFlat b1_Qn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval d = 0 := by
    have h1' := (mul_eq_zero.mp hP1_raw).resolve_left (by norm_num)
    simp only [b1_Qp, b1_Qn, toUniFlat, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_monomial,
      Polynomial.map_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_monomial,
      Polynomial.eval_zero, Int.coe_castRingHom, Nat.coe_castRingHom, Int.cast_natCast]
    linear_combination h1'
  exact no_common_root_sparse_mod101 b1_cert d hP0 hP1

def polyG2_0 {F : Type*} [CommRing F] (d g : F) : F :=
  (((8400 : F) * d ^ 5 + -((76800 : F) * d ^ 4) + -((60 : F) * d ^ 3 * g ^ 2) + (410040 : F) * d ^ 3 + (370 : F) * d ^ 2 * g ^ 2 + -((635180 : F) * d ^ 2) + -((444 : F) * d * g ^ 2) + (218880 : F) * d) +
  (-((27 : F) * g ^ 2) + (10314 : F)))
def treeG2_0_p : BlockTree := (BlockTree.leaf 0 [(0, 0x284a), (1, 0x35700), (3, 0x641b8), (5, 0x20d0), (102, 0x172)])
def treeG2_0_n : BlockTree := (BlockTree.leaf 2 [(0, 0x9b12c), (2, 0x12c00), (98, 0x1b), (99, 0x1bc), (101, 0x3c)])
lemma treeG2_0_eval {F : Type*} [CommRing F] (d g : F) :
    evalRadixTree 2 50 ![d, g] treeG2_0_p - evalRadixTree 2 50 ![d, g] treeG2_0_n = polyG2_0 d g := by
  simp only [treeG2_0_p, treeG2_0_n, evalRadixTree, shiftList, evalRadixFlat,
    Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, polyG2_0]
  norm_num
  try ring

def polyG2_1 {F : Type*} [CommRing F] (d g : F) : F :=
  ((((1440000 : F) * d ^ 7 + (180000 : F) * d ^ 6 * g + -((4968000 : F) * d ^ 6) + -((48000 : F) * d ^ 5 * g ^ 2) + -((5110800 : F) * d ^ 5 * g) + -((177264000 : F) * d ^ 5) + (1800 : F) * d ^ 4 * g ^ 3 + (728000 : F) * d ^ 4 * g ^ 2) +
  ((51553200 : F) * d ^ 4 * g + (1329136800 : F) * d ^ 4 + -((19200 : F) * d ^ 3 * g ^ 3) + -((3991200 : F) * d ^ 3 * g ^ 2) + -((200017040 : F) * d ^ 3 * g) + -((3097958400 : F) * d ^ 3) + (63270 : F) * d ^ 2 * g ^ 3 + (9169200 : F) * d ^ 2 * g ^ 2)) +
  (((284706780 : F) * d ^ 2 * g + (3648180480 : F) * d ^ 2 + -((59130 : F) * d * g ^ 3) + -((6998400 : F) * d * g ^ 2) + -((165324348 : F) * d * g) + -((1705027680 : F) * d) + -((3645 : F) * g ^ 3) + -((437400 : F) * g ^ 2)) +
  ((1351566 : F) * g + (45012672 : F))))
def treeG2_1_p : BlockTree := (BlockTree.leaf 0 [(0, 0x2aed6c0), (2, 0xd972d100), (4, 0x4f3904a0), (7, 0x15f900), (50, 0x149f8e), (52, 0x10f847dc), (54, 0x312a3b0), (56, 0x2bf20), (102, 0x8be930), (104, 0xb1bc0), (152, 0xf726), (154, 0x708)])
def treeG2_1_n : BlockTree := (BlockTree.leaf 1 [(0, 0x65a0a860), (2, 0xb8a71800), (4, 0xa90d580), (5, 0x4bce40), (50, 0x9daa63c), (52, 0xbec0490), (54, 0x4dfc10), (99, 0x6ac98), (100, 0x6ac980), (102, 0x3ce6a0), (104, 0xbb80), (149, 0xe3d), (150, 0xe6fa), (152, 0x4b00)])
lemma treeG2_1_eval {F : Type*} [CommRing F] (d g : F) :
    evalRadixTree 2 50 ![d, g] treeG2_1_p - evalRadixTree 2 50 ![d, g] treeG2_1_n = polyG2_1 d g := by
  simp only [treeG2_1_p, treeG2_1_n, evalRadixTree, shiftList, evalRadixFlat,
    Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, polyG2_1]
  norm_num
  try ring

def polyG2_2 {F : Type*} [CommRing F] (d g : F) : F :=
  (((((38880000000 : F) * d ^ 12 + -((7776000000 : F) * d ^ 11 * g) + (81648000000 : F) * d ^ 11 + -((200880000 : F) * d ^ 10 * g ^ 2) + -((4276800000 : F) * d ^ 10 * g) + -((8670142800000 : F) * d ^ 10) + (264600000 : F) * d ^ 9 * g ^ 3 + -((8127000000 : F) * d ^ 9 * g ^ 2)) +
  ((1039262400000 : F) * d ^ 9 * g + (26145860400000 : F) * d ^ 9 + -((32400000 : F) * d ^ 8 * g ^ 4) + -((644400000 : F) * d ^ 8 * g ^ 3) + (359911620000 : F) * d ^ 8 * g ^ 2 + -((4673758320000 : F) * d ^ 8 * g) + (475470246240000 : F) * d ^ 8 + (1170000 : F) * d ^ 7 * g ^ 5)) +
  (((313200000 : F) * d ^ 7 * g ^ 4 + -((59647590000 : F) * d ^ 7 * g ^ 3) + -((4116240504000 : F) * d ^ 7 * g ^ 2) + -((13827821040000 : F) * d ^ 7 * g) + -((3980628891360000 : F) * d ^ 7) + -((16755000 : F) * d ^ 6 * g ^ 5) + (1531440000 : F) * d ^ 6 * g ^ 4 + (746058780000 : F) * d ^ 6 * g ^ 3) +
  ((22176328011000 : F) * d ^ 6 * g ^ 2 + (151185314808000 : F) * d ^ 6 * g + (13506244127244000 : F) * d ^ 6 + (57538500 : F) * d ^ 5 * g ^ 5 + -((33245100000 : F) * d ^ 5 * g ^ 4) + -((3969270701000 : F) * d ^ 5 * g ^ 3) + -((66181273866600 : F) * d ^ 5 * g ^ 2) + -((480689360712000 : F) * d ^ 5 * g)))) +
  (((-((26532255148740000 : F) * d ^ 5) + (233921250 : F) * d ^ 4 * g ^ 5 + (179008785000 : F) * d ^ 4 * g ^ 4 + (11040773692500 : F) * d ^ 4 * g ^ 3 + (114198740290800 : F) * d ^ 4 * g ^ 2 + (852596694655200 : F) * d ^ 4 * g + (31673015423834400 : F) * d ^ 4 + -((2074994550 : F) * d ^ 3 * g ^ 5)) +
  (-((443655792000 : F) * d ^ 3 * g ^ 4) + -((16256310349500 : F) * d ^ 3 * g ^ 3) + -((103421357697960 : F) * d ^ 3 * g ^ 2) + -((844260658322400 : F) * d ^ 3 * g) + -((22401679187368800 : F) * d ^ 3) + (4879433925 : F) * d ^ 2 * g ^ 5 + (510983802000 : F) * d ^ 2 * g ^ 4 + (11472853393350 : F) * d ^ 2 * g ^ 3)) +
  (((33201375656220 : F) * d ^ 2 * g ^ 2 + (442458008744400 : F) * d ^ 2 * g + (7540341203910240 : F) * d ^ 2 + -((3596904225 : F) * d * g ^ 5) + -((207911529000 : F) * d * g ^ 4) + -((2635239756150 : F) * d * g ^ 3) + (5592822597036 : F) * d * g ^ 2 + -((26774084185200 : F) * d * g)) +
  (-((372770541974880 : F) * d) + -((225370350 : F) * g ^ 5) + -((13861752750 : F) * g ^ 4) + -((206931315600 : F) * g ^ 3) + -((515514776112 : F) * g ^ 2) + (420972130800 : F) * g + (4998702238272 : F)))))
def treeG2_2_p : BlockTree := (BlockTree.leaf 0 [(0, 0x48bd9df0a40), (2, 0x1ac9e67ef1be60), (4, 0x708670914d9920), (6, 0x2ffbdb83743ee0), (8, 0x1b0700b20df00), (9, 0x17c78eb8b380), (11, 0x1302999c00), (12, 0x90d6db800), (50, 0x6203e4f1f0), (52, 0x19269c87071d0), (54, 0x3076ea31f20e0), (56, 0x898092fc00c0), (59, 0xf1f8ddbe00), (101, 0x5162e3445ac), (102, 0x1e324c33b91c), (104, 0x67dcf7594cf0), (106, 0x142b54274cf8), (108, 0x53cc677da0), (152, 0xa6f3b59dfc6), (154, 0xa0aa164dc54), (156, 0xadb4918d60), (159, 0xfc579c0), (202, 0x76f9020c90), (204, 0x29adc14a68), (206, 0x5b47eb80), (207, 0x12ab0d80), (252, 0x122d640c5), (254, 0xdf15ae2), (255, 0x36df7c4), (257, 0x11da50)])
def treeG2_2_n : BlockTree := (BlockTree.leaf 1 [(0, 0x1530867bcb560), (2, 0x4f96356255db60), (4, 0x5e42f20b3b0da0), (6, 0xe245c630d5b00), (9, 0x7e2acc82080), (50, 0x1859d3c6ec70), (52, 0x2ffd9c0a31be0), (54, 0x1b52f3697b140), (56, 0xc938a5c7180), (57, 0x44031b45580), (59, 0xfeeaca00), (60, 0x1cf7c5800), (99, 0x7807133a30), (102, 0x5e0fa949aba8), (104, 0x3c310751d168), (106, 0x3be630d94c0), (108, 0x1e4682dc0), (109, 0xbf92f80), (149, 0x302e114b90), (150, 0x26590879176), (152, 0xec8f79a8ebc), (154, 0x39c2af85bc8), (156, 0xde345fe70), (157, 0x2668c380), (199, 0x33a398fae), (200, 0x30687e2a28), (202, 0x674bf22580), (204, 0x7bd8ff7e0), (207, 0x1ee6280), (249, 0xd6ee0ee), (250, 0xd6646721), (252, 0x7bade776), (255, 0xffa938)])
lemma treeG2_2_eval {F : Type*} [CommRing F] (d g : F) :
    evalRadixTree 2 50 ![d, g] treeG2_2_p - evalRadixTree 2 50 ![d, g] treeG2_2_n = polyG2_2 d g := by
  simp only [treeG2_2_p, treeG2_2_n, evalRadixTree, shiftList, evalRadixFlat,
    Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, polyG2_2]
  norm_num
  try ring

def b2_Pp : List (ℕ × ℕ) := [(3, 0xcdeb0ff2c141668), (4, 0xac8a604fb9e44f94), (6, 0x40ad08c5cccbd14a8), (8, 0x21c06afe07faaa008), (10, 0x421f29ad7cb40e10), (12, 0x200ed31f3061b60), (14, 0x30093c53661c0), (16, 0x5f8dbf0800)]
def b2_Pn : List (ℕ × ℕ) := [(0, 0x13da4c5abe829), (1, 0x7d6982cacb8526), (2, 0x98bb8e5b7ec70c6), (5, 0x28fd9ec2962cc5c20), (7, 0x3a0e417539948aee0), (9, 0xdd40af5f1b274c30), (11, 0xdf1ff7b523e34c0), (13, 0x3142803b4d7040), (15, 0x1ae1b5cbdc00)]
def b2_Pm : List (ℕ × ℕ) := [(0, 41), (1, 76), (2, 1), (3, 16), (4, 9), (5, 52), (6, 25), (7, 98), (8, 53), (9, 44), (10, 56), (11, 10), (12, 85), (13, 65), (14, 28), (15, 80), (16, 64)]
def b2_Qp : List (ℕ × ℕ) := [(3, 0x2daa8e2f75e83a2fe306a8b77c90), (4, 0x48c78cbec3cda911cf09758002519), (5, 0x3a16a75f605edd39c9ab94266c68a), (7, 0x3308cf0876bfc9b55a48eda8e61c730), (10, 0x25ca2bb2d9bd3624f1816d311c1724f4), (12, 0x2337f3a00e8827c567c3d88eedc1738c), (15, 0x1b066f90ae202f446c587e39739dff00), (17, 0x6e27b4230b641dacde0cbc490bb39a0), (19, 0x59002b98125d8c6c84edfeb62eba00), (21, 0x42bfbc9566fb738119f3b295d100), (22, 0x5c14fb4681e32062c8cb901300), (23, 0x539f7368157aaaf30b234c59200), (25, 0x319b5e51d49fa126ae6e2fa000), (28, 0x53b25bd68f89c4ca0574000), (30, 0x2e1305b81a21358718000)]
def b2_Qn : List (ℕ × ℕ) := [(0, 0xd2b1aae20701dbf7cafe8f79), (1, 0x3381461d63fca6d4bf99663c4c), (2, 0x2d3e498436ca608ff302af6d4cd), (6, 0xe1c9974420d72af2b662da4763f6be), (8, 0x21791cccc96343f50b4607432809760), (9, 0xc44df5f70d817e5388a2a9e95e4a038), (11, 0x33a167e2189503d5f131479525254a20), (13, 0x6bc9ab05d1c12fe0e5598ff55ea0a8), (14, 0x187555a6290ce929453e022e960ea698), (16, 0x10c9ac1897e967668c72787c309c1b90), (18, 0x1e9dc3d4173bc4e2413a6f25e082f20), (20, 0x927e84525458c30b63e0a74a43500), (24, 0x18493c4924284e27b2e34f76a00), (26, 0x2d9739312077cba0394ff8000), (27, 0xc10778ff5b173eef17ca000), (29, 0x64aafdf6644b7467868000)]
def b2_Qm : List (ℕ × ℕ) := [(0, 21), (1, 52), (2, 71), (3, 13), (4, 58), (5, 57), (6, 93), (7, 38), (8, 96), (9, 42), (10, 9), (11, 85), (12, 59), (13, 69), (14, 92), (15, 32), (16, 24), (17, 89), (18, 96), (19, 73), (20, 23), (21, 7), (22, 15), (23, 95), (24, 22), (25, 39), (26, 80), (27, 33), (28, 45), (29, 56), (30, 73)]
def b2_Am : List (ℕ × ℕ) := [(0, 46), (1, 51), (2, 39), (3, 18), (4, 12), (5, 75), (6, 46), (7, 86), (8, 96), (9, 98), (10, 23), (11, 24), (12, 23), (13, 29), (14, 34), (15, 95), (16, 14), (17, 44), (18, 55), (19, 21), (20, 12), (21, 50), (22, 82), (23, 91), (24, 14), (25, 27), (26, 50), (27, 58), (28, 71)]
def b2_Bm : List (ℕ × ℕ) := [(0, 93), (1, 76), (2, 4), (3, 63), (4, 99), (5, 5), (6, 13), (7, 17), (8, 95), (9, 73), (10, 27), (11, 72), (12, 19), (13, 54), (14, 18)]

lemma b2_cert : checkModBezout101 (2 ^ 152) 72 16
    b2_Pp b2_Pn b2_Pm b2_Qp b2_Qn b2_Qm b2_Am b2_Bm = true := by
  decide +kernel

def b2_P_tree_p : BlockTree := BlockTree.leaf 0 b2_Pp
def b2_P_tree_n : BlockTree := BlockTree.leaf 0 b2_Pn
def b2_Q_tree_p : BlockTree := BlockTree.leaf 0 b2_Qp
def b2_Q_tree_n : BlockTree := BlockTree.leaf 0 b2_Qn
def b2_el1_Up : BlockTree := (BlockTree.leaf 4 [(0, 0x5f71349539eb9a0), (3, 0x8672978077b5a80), (6, 0xb732aac53a200), (7, 0x4cd075d170ee00), (9, 0x4e246e2975800), (11, 0x36b1218d000), (47, 0x51cc6320e8c), (48, 0x141db8bbfa5f0), (49, 0x13e0c9e49971e8), (50, 0x3cac1b79809044), (52, 0x34dfc1bb93fff80), (54, 0x252993f400ccde0), (56, 0x4354517f64a380), (58, 0x146c36217bac0), (60, 0x931a36ee00), (96, 0x11bd1f3), (97, 0x14db06924a), (98, 0x3ded91cba04), (99, 0x38449d8c53d8), (100, 0x9ff44c0f8878), (102, 0x8f8620262ad30), (104, 0x57b5352a12db0), (106, 0x73d24ca1d280), (108, 0x12a4745a200)])
def b2_el1_Un : BlockTree := (BlockTree.leaf 0 [(0, 0x611f4ffec28), (1, 0x22c6c2222ab30), (2, 0x304e79741912e0), (3, 0xd8531b4dc94700), (5, 0x45205fd23f14240), (6, 0x61bf8e032289b00), (8, 0x2266926cae2dd80), (9, 0xc39522916f6000), (12, 0x1e3b0d300b9a00), (14, 0x65fb480ce000), (50, 0xc6e2bcf12), (55, 0x1a4aa03bc193d30), (57, 0x38c1b3d2ce6bdb0), (59, 0xf8af755fcc4660), (61, 0xbbb538b813e40), (63, 0x1474a828ad80), (105, 0x48b383d80bc18), (107, 0x922e6a0204dd0), (109, 0x2036b1cb48d40), (111, 0xf87375021c0), (113, 0xa2f1b6f00)])
def b2_el1_Wp : BlockTree := (BlockTree.leaf 0 [(0, 0x188e9fb6), (1, 0x8dd370e98), (2, 0x10c44448da0), (3, 0xbca24ad9ce8), (4, 0x12a259e1fcf4), (6, 0x26028636e4270), (8, 0x1afc58729eac0), (10, 0x27cb3974cbc0), (12, 0x70a5808340), (55, 0x8550df2a098), (57, 0xdf4e4298e70), (59, 0x2327702e9e0), (61, 0x86a3e34c0)])
def b2_el1_Wn : BlockTree := (BlockTree.leaf 5 [(0, 0x107b966afd048), (2, 0x2a371cbd076d0), (4, 0xa7d1c2667ce0), (6, 0x59759b16ac0), (8, 0x426279f00), (45, 0x21a35), (46, 0x278cd780), (47, 0x75fbb01dc), (48, 0x6c56ea1f60), (49, 0x147656b2288), (51, 0xf289c3501a0), (53, 0x74b252392f0), (55, 0x5ea3c013c0), (57, 0x56e75080)])
def b2_el1_Gp : BlockTree := (BlockTree.leaf 0 [(0, 0x90), (1, 0x12c0), (2, 0x9100), (4, 0x3840)])
def b2_el1_Gn : BlockTree := (BlockTree.leaf 3 [(0, 0xbb80)])
lemma b2_el1_cert : checkComb2Tree (2 ^ 104) 2 50
    [15, 2] [5, 2] [13, 1] [7, 3] [4, 0] [16, 0]
    b2_el1_Up b2_el1_Un treeG2_0_p treeG2_0_n
    b2_el1_Wp b2_el1_Wn treeG2_1_p treeG2_1_n
    b2_el1_Gp b2_el1_Gn b2_P_tree_p b2_P_tree_n = true := by
  decide +kernel

lemma b2_el1_G_ne {F : Type*} [Field F] [CharZero F]
    {d g : F} (hd9 : 2 * d - 9 ≠ 0) (hnum : 30 * d ^ 2 - 50 * d - 3 ≠ 0) :
    evalRadixTree 2 50 ![d, g] b2_el1_Gp - evalRadixTree 2 50 ![d, g] b2_el1_Gn ≠ 0 := by
  have heq : evalRadixTree 2 50 ![d, g] b2_el1_Gp - evalRadixTree 2 50 ![d, g] b2_el1_Gn =
      (16 : F) * (2 * d - 9) ^ 0 * (30 * d ^ 2 - 50 * d - 3) ^ 2 := by
    simp only [b2_el1_Gp, b2_el1_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 0 hd9)) (pow_ne_zero 2 hnum)

def b2_el2_Up : BlockTree := (BlockTree.node (BlockTree.leaf 3 [(0, 0x13e358b5153a260c6643e9be90), (1, 0x9fb4e1426275ae23e8f7a00104c), (2, 0x476a5132d5715fc354fbe44a28b8), (5, 0x4adb7def367f117b1db6b095769360), (7, 0x3c794a24b82269da6b81ef1727517d0), (9, 0xd6a9b14b7250a32dfe50b71c46aec70), (11, 0xf82e5b889b7a71c01400486e7806cc0), (13, 0x625710154c1cb158be9fcf64ebbd900), (15, 0xcd79b66365046de28618dc217d7000), (17, 0x6e15ae1d82b56cbf580b345cab700), (20, 0x2b76f4a75e58ab47f071eaebc00), (23, 0xad25efcae652fc671d120000), (26, 0x9ba791f3a404d4c530000), (49, 0x37483d55d36a5fa5c0753f8), (50, 0xd7cbf4598166d59bcd4be150), (51, 0x677a1ab287f727be6d6decdf8), (54, 0xfd9158af0a89785fd4dfcf4ea20), (55, 0x1065b89c4c8628d390b24ae1250e0), (57, 0xc28316f5288067ff37dc5bee883e0), (59, 0xc2c5d8b2b855e933452157df25d00), (62, 0x7d54b30da06e8333d99cd9e0b6b00), (64, 0x3147730c3f9b983c2693f42beac00), (66, 0x502cc21b4157dab5ce38b2f55400), (68, 0x2003a0b5422d703135f17236000), (71, 0x893b1582e7bb81abe024a000), (73, 0x3e350a9874686265234000), (74, 0xcd0177975786edaf10000), (97, 0x1d6e025bd0c30fd832b8a), (98, 0x88cc331afe4166372d3bda), (99, 0xcd6bb50a9579afe78cdcff6), (100, 0x2bcbfa1a19e7d8849fc942f8), (103, 0x16f8210d8a76722733e3047b64), (104, 0x1124bd0e894185b96444ac2a9828), (107, 0x427542e0ce677980643ed7af7f870), (109, 0xe10866cba560d4c178ff8faf2ccc0), (111, 0xb51f5a37a5fee8339a866a599f540), (113, 0x3046c9856e25035886b4b69ecea00), (115, 0x48207757b463d3d01fcf410aef00), (117, 0x217fbdd3960e2d5ef01167c2800), (119, 0x1f313fb113ebcd72ddff21800), (120, 0x2d004eaa4fa0f6206f29d000), (122, 0x630278c3356254be158000), (147, 0xf95767024899c3842fdc), (148, 0x6217ff51e64e054705c3f9), (149, 0xf542ebaf1b8484ab8e7928e), (150, 0x12af03ee2f682f803a2b88e72), (151, 0xa32e2f5b4c262977a8485e1e5), (152, 0x80d8842256284eb66fa03d890)]) (BlockTree.leaf 158 [(0, 0x1d57bba7625db2b4ee1fcf0fe7fe), (2, 0x11202fee1d48eb29587204f33064c), (4, 0x1a4cfe194e9c1719f24a4bc756a10), (6, 0xc05608f94cf5a539ecfcd9218420), (8, 0x1dbb5ca57c0451a3130b2c09dd60), (10, 0x177489976f7abf549ece51e7cc0), (12, 0x35f34b1e4105075dee62d9100), (13, 0x150b6e9bde9d833b0cc07300), (15, 0xf2a3bb3e91f3106e005c00), (18, 0xa4cfec5e56a7ff7e000), (42, 0x5fcb3e70a518d1b2836), (43, 0x268d5ee272a28810f4167), (44, 0x632a3566dd386cd61bc7b8), (45, 0x7dd291d1d7aa8557f8bd39c), (46, 0x4a32db99faf97d4e90013b53), (47, 0x80b4fa94c4e8dfad05b029a8), (50, 0xc03bca956ebe5ebbad2f3e5d98), (52, 0x46dd9751cfa1efcbff675996320), (54, 0x43c1954680d51d9ef7e23bc7110), (56, 0x10ee048159ba8a26f9fddd35f60), (58, 0xf3cbfd68d2e4ed6d82bb22c00), (61, 0x26df734fd1c6979ffeb7a100), (63, 0x97b1509c77b40f76969000), (66, 0x133199450fa59102d000)]))
def b2_el2_Un : BlockTree := (BlockTree.node (BlockTree.leaf 0 [(0, 0x1937f353b8781d6edff6554), (1, 0x6ede4b3e74e2cd43f47eed50), (2, 0x8ea9d6cb59808d5aab40c299c), (6, 0x1888027679349260d3340b0423b10), (7, 0x6ee79f52a6b201236d9701d7954e0), (9, 0x146b5f74f3c7f2366e75d9be9c59be0), (11, 0x83bfc143d3cd03253fe41ce7618cc80), (13, 0x108511fa9c6aee2ca4bb5fc06eafa160), (15, 0xb28ede301d48dfb9e97e8eacc23dd00), (17, 0x29228f49bb355f4bc60d2920382a480), (19, 0x2e33b2c8435a43855a14ea0e7df500), (21, 0x7feaea680f07bed26e953252e400), (22, 0x7a9391787f3cf1a5b5599e39800), (24, 0x30418e9f49e283aa5271436800), (25, 0x329fc4dace421444c308e0000), (27, 0x56789786bc02f642a5fc000), (28, 0x9add81935359bb25d50000), (50, 0xe9ccb0e461536db3ec78), (51, 0x243a9a8207af7cb5be4600), (55, 0xa1dcc1d028a163dd832225bfe0), (56, 0x851fce97c7627630b9d737d04e0), (59, 0x54ff96016bb0aae84929f36848020), (61, 0x10109775edda44b340714ce8e81140), (63, 0x2b4272c134dcad380ec49321df000), (64, 0x55deb66e310deba91175948a7c380), (66, 0x5f4dd915aa3fcd4a9979d2d79c800), (68, 0x1267ff40503344089e10fdd265a00), (70, 0xf8d9df8dea14693d1b24bfd6800), (72, 0x21727ecba68357dd4499a5a800), (73, 0x159b84668ae8181196fe05000), (75, 0xcb62f8bcfe4f3185fd0a000), (78, 0xd84fa6a3fc346bf00000), (104, 0xa15b1f03f0522f058dd8f33fc), (105, 0x7b431a2eb10cdb8cf96abbad8c), (108, 0x196bba9677f76f39ff17c5ee83e0), (109, 0xd58be79cf4c052652369e8ad89f0), (111, 0x99021aa4c7742877603db4fe3e940), (113, 0xea4558cc4fdf8d6d4062b32301380), (115, 0x6a94e78d0d47129d675af5c742980), (117, 0x10dc67ce130743d7e445a3d188700), (119, 0xe7b275789f78fc13b9b60ab9c00), (121, 0x324521a86001ec01e9a2f22c00), (124, 0x78ce5a674dbb5199df50000), (126, 0x846d7ede0bb6992f8000), (127, 0x16e532d9cbec775e0000), (156, 0x157e74e06ab4a8b043f1df7a4ec), (157, 0x2a714a0d5f9cda8ec282e15c60), (159, 0x7af185bb792b16ef7fab7f9b3874)]) (BlockTree.leaf 161 [(0, 0x192106ed58d71b5fa45d18fb784d0), (2, 0x146d9548dfcabab2ac4e3e1f2c4f0), (4, 0x5685794b433d0917e65f29eff8c0), (6, 0x7b68033e271188368f6e2e74ac0), (8, 0x309e0bf48e2b7d3f55a354a900), (11, 0xb132a0dbbc3de02277c1000), (13, 0x2e2f8552064b531a6d800), (14, 0xcdd4f1d7db04af9fa000), (45, 0x885ff683fc75829e38eccd116), (46, 0xaaffae853592f5225005dac8c), (48, 0x277c3ac1d7292f0e5f1c7aa3f10), (50, 0x52e8534b40d7a638dc27c489550), (52, 0x27d890acc5477ef22b158713000), (54, 0x50e19a7a868fd5cbad494afec0), (56, 0xe9936e788e755ebc06f52600), (57, 0x6b7b9ed9a566c6fc78c92500), (59, 0x68a3786a42f25aed6487200), (61, 0x3e5c0a9f72d5691732c00), (62, 0xac1cb4b4eeaecc646800), (64, 0xa79c55487064fb2000)]))
def b2_el2_Wp : BlockTree := (BlockTree.leaf 0 [(0, 0xeefed14fc82659), (1, 0x62631174318c31a7), (2, 0x10259cfc98bbd3f969), (3, 0x14d440ebe6318378b26), (4, 0xc55ebd114051a9f2d0e), (5, 0x11f50208ec0ea7fdab2a), (8, 0x25897945c86c676324a94c), (10, 0xee4e505cabdfcd081392f0), (12, 0xe608f6358cc7e664aa7c00), (14, 0x397c951039d88e2d8d8320), (16, 0x40e91a6cd830cc6b32cc0), (18, 0x1031771bca0942c84d00), (21, 0x2546b43b1ca931800), (56, 0x10832351d861e53f9350), (57, 0x1d84bc6049a328a711a0), (59, 0x440813caabbcc90c501a0), (61, 0x70e7ee776c172158ace20), (63, 0x28ffb3ce36edefe9e3dc0), (65, 0x3e512180d2c8665a4500), (67, 0x1450d164e25f4099d00), (70, 0x2e9095ccfa866c00)])
def b2_el2_Wn : BlockTree := (BlockTree.leaf 6 [(0, 0x1995787b4065d77c350a6), (1, 0x19f0371a49142a6bc9588), (3, 0x8183289fcaa9958351fea0), (5, 0x1199aa0507eb6653fb96ed0), (7, 0x86ac6f4cfb38be2cf1db60), (9, 0x11f4a9e64ea617e9c9c700), (11, 0xa38931377868e0d5d200), (13, 0xa4c5f54e55c9f76700), (14, 0xe95542fcbcd6cb400), (16, 0x1a50de9f8ecdd800), (44, 0xc08aadc260f2f), (45, 0x4dda4c15d0694dd), (46, 0xc9ac7185268dbd21), (47, 0x102ff9abbe9b5434ce), (48, 0x9cf667a4ad928151f2), (49, 0x14e67347ad9dd60c3dc), (52, 0x174628bd5dd9229879060), (54, 0x6d0c36265fd14bc7e9330), (56, 0x50abc660f8719a97302e0), (58, 0xef7d2f47150e8d184b80), (60, 0xb304744ef6c8f04d000), (62, 0x10b22968cd45eed600), (63, 0xd977cd9c61e63800), (65, 0x2334f34c7f95800)])
def b2_el2_Gp : BlockTree := (BlockTree.leaf 0 [(0, 0x48), (1, 0x960), (2, 0x4880), (4, 0x1c20)])
def b2_el2_Gn : BlockTree := (BlockTree.leaf 3 [(0, 0x5dc0)])
lemma b2_el2_cert : checkComb2Tree (2 ^ 168) 2 50
    [29, 4] [5, 2] [22, 1] [12, 5] [4, 0] [30, 0]
    b2_el2_Up b2_el2_Un treeG2_0_p treeG2_0_n
    b2_el2_Wp b2_el2_Wn treeG2_2_p treeG2_2_n
    b2_el2_Gp b2_el2_Gn b2_Q_tree_p b2_Q_tree_n = true := by
  decide +kernel

lemma b2_el2_G_ne {F : Type*} [Field F] [CharZero F]
    {d g : F} (hd9 : 2 * d - 9 ≠ 0) (hnum : 30 * d ^ 2 - 50 * d - 3 ≠ 0) :
    evalRadixTree 2 50 ![d, g] b2_el2_Gp - evalRadixTree 2 50 ![d, g] b2_el2_Gn ≠ 0 := by
  have heq : evalRadixTree 2 50 ![d, g] b2_el2_Gp - evalRadixTree 2 50 ![d, g] b2_el2_Gn =
      (8 : F) * (2 * d - 9) ^ 0 * (30 * d ^ 2 - 50 * d - 3) ^ 2 := by
    simp only [b2_el2_Gp, b2_el2_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 0 hd9)) (pow_ne_zero 2 hnum)

theorem branch2_impossible {F : Type*} [Field F] [CharZero F]
    {B d g t x u : F} (hB : B ≠ 0) (hg : g ≠ 0)
    (h0 : cornerNum0 B d 0 g t x u = 0)
    (h1 : cornerNum1 B d 0 g t x u = 0)
    (h2 : cornerNum2 B d 0 g t x u = 0)
    (h3 : cornerNum3 B d 0 g t x u = 0)
    (h4 : cornerNum4 B d 0 g t x u = 0)
    (h5 : cornerNum5 B d 0 g t x u = 0) : False := by
  obtain ⟨hd9, hnum, hpiv⟩ := guards_f0 hB h3

  have hG0_fac : (-5 : F) * g ^ 0 * (2 * d - 9) ^ 0 * polyG2_0 d g = 0 := by
    let qx_0 : F := (0 : F)
    let qt_0 : F := (0 : F)
    let qb_0 : F := -((3300 : F) * B * d) + (14850 : F) * B + (1800 : F) * d ^ 3 + -((14400 : F) * d ^ 2) + -((10 : F) * d * g ^ 2) + (61500 : F) * d + (45 : F) * g ^ 2 + -((23940 : F))
    unfold polyG2_0
    unfold cornerNum0 at h0
    unfold cornerNum4 at h4
    unfold cornerNum1 at h1
    linear_combination (5 * (2 * d - 9)) ^ 2 * (-((6 : F) * g)) ^ 0 * (-((1080 : F))) ^ 0 * h0 -
      (5 * (2 * d - 9)) ^ 2 * (-((6 : F) * g)) ^ 0 * qx_0 * h4 -
      (5 * (2 * d - 9)) ^ 2 * qt_0 * h1 - qb_0 * hpiv
  have hG0 : evalRadixTree 2 50 ![d, g] treeG2_0_p - evalRadixTree 2 50 ![d, g] treeG2_0_n = 0 := by
    rw [treeG2_0_eval]
    exact (mul_eq_zero.mp hG0_fac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 0 hg)) (pow_ne_zero 0 hd9))

  have hG1_fac : (-30 : F) * g ^ 0 * (2 * d - 9) ^ 0 * polyG2_1 d g = 0 := by
    let qx_1 : F := (0 : F)
    let qt_1 : F := (120 : F) * B + (720 : F) * d + -((18 : F) * g) + -((600 : F))
    let qb_1 : F := ((((792000 : F) * B ^ 2 * d ^ 2 + -((7128000 : F) * B ^ 2 * d) + (16038000 : F) * B ^ 2 + (21096000 : F) * B * d ^ 3 + -((1148400 : F) * B * d ^ 2 * g) + -((234636000 : F) * B * d ^ 2) + (10335600 : F) * B * d * g + (800085600 : F) * B * d) +
    (-((23255100 : F) * B * g) + -((771379200 : F) * B) + -((1440000 : F) * d ^ 5) + (756000 : F) * d ^ 4 * g + (90072000 : F) * d ^ 4 + -((72000 : F) * d ^ 3 * g ^ 2) + -((15310800 : F) * d ^ 3 * g) + -((1092888000 : F) * d ^ 3))) +
    (((1800 : F) * d ^ 2 * g ^ 3 + (972000 : F) * d ^ 2 * g ^ 2 + (113145600 : F) * d ^ 2 * g + (4726968000 : F) * d ^ 2 + -((16200 : F) * d * g ^ 3) + -((4374000 : F) * d * g ^ 2) + -((320159520 : F) * d * g) + -((7270891200 : F) * d)) +
    ((36450 : F) * g ^ 3 + (6561000 : F) * g ^ 2 + (234708840 : F) * g + (3450023280 : F))))
    unfold polyG2_1
    unfold cornerNum2 at h2
    unfold cornerNum4 at h4
    unfold cornerNum1 at h1
    linear_combination (5 * (2 * d - 9)) ^ 3 * (-((6 : F) * g)) ^ 1 * (-((1080 : F))) ^ 0 * h2 -
      (5 * (2 * d - 9)) ^ 3 * (-((6 : F) * g)) ^ 1 * qx_1 * h4 -
      (5 * (2 * d - 9)) ^ 3 * qt_1 * h1 - qb_1 * hpiv
  have hG1 : evalRadixTree 2 50 ![d, g] treeG2_1_p - evalRadixTree 2 50 ![d, g] treeG2_1_n = 0 := by
    rw [treeG2_1_eval]
    exact (mul_eq_zero.mp hG1_fac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 0 hg)) (pow_ne_zero 0 hd9))

  have hG2_fac : (-194400 : F) * g ^ 0 * (2 * d - 9) ^ 0 * polyG2_2 d g = 0 := by
    let qx_2 : F := -((1620 : F) * B) + -((9720 : F) * d) + (8100 : F)
    let qt_2 : F := (((-((115473600 : F) * B ^ 3) + -((10497600 : F) * B ^ 2 * d * g) + -((3422217600 : F) * B ^ 2 * d) + -((5248800 : F) * B ^ 2 * g) + (5546232000 : F) * B ^ 2 + (209952000 : F) * B * d ^ 3 + -((41990400 : F) * B * d ^ 2 * g) + -((20470320000 : F) * B * d ^ 2)) +
    ((20995200 : F) * B * d * g ^ 2 + (755827200 : F) * B * d * g + (47344176000 : F) * B * d + -((1399680 : F) * B * g ^ 3) + -((73483200 : F) * B * g ^ 2) + (10497600 : F) * B * g * t + -((1846177920 : F) * B * g) + -((24469905600 : F) * B))) +
    (((1259712000 : F) * d ^ 4 + -((125971200 : F) * d ^ 3 * g) + -((25614144000 : F) * d ^ 3) + (16796160 : F) * d ^ 2 * g ^ 2 + (1658620800 : F) * d ^ 2 * g + (43774992000 : F) * d ^ 2 + -((22394880 : F) * d * g ^ 2) + (62985600 : F) * d * g * t) +
    (-((1706909760 : F) * d * g) + -((17174073600 : F) * d) + -((4199040 : F) * g ^ 2 * t) + (699840 : F) * g ^ 2 + -((52488000 : F) * g * t) + -((123521760 : F) * g) + -((1872072000 : F)))))
    let qb_2 : F := (((((-((76212576000000 : F) * B ^ 4 * d ^ 4) + (1371826368000000 : F) * B ^ 4 * d ^ 3 + -((9259827984000000 : F) * B ^ 4 * d ^ 2) + (27779483952000000 : F) * B ^ 4 * d + -((31251919446000000 : F) * B ^ 4) + -((6928416000000 : F) * B ^ 3 * d ^ 5 * g) + -((3831414048000000 : F) * B ^ 3 * d ^ 5) + (62985600000 : F) * B ^ 3 * d ^ 4 * g ^ 2) +
    ((155889360000000 : F) * B ^ 3 * d ^ 4 * g + (76553223120000000 : F) * B ^ 3 * d ^ 4 + -((1133740800000 : F) * B ^ 3 * d ^ 3 * g ^ 2) + -((1403004240000000 : F) * B ^ 3 * d ^ 3 * g) + -((599204404180800000 : F) * B ^ 3 * d ^ 3) + (7652750400000 : F) * B ^ 3 * d ^ 2 * g ^ 2 + (6313519080000000 : F) * B ^ 3 * d ^ 2 * g + (2279418898600800000 : F) * B ^ 3 * d ^ 2)) +
    ((-((22958251200000 : F) * B ^ 3 * d * g ^ 2) + -((14205417930000000 : F) * B ^ 3 * d * g) + -((4161156245373600000 : F) * B ^ 3 * d) + (25828032600000 : F) * B ^ 3 * g ^ 2 + (12784876137000000 : F) * B ^ 3 * g + (2847902186606400000 : F) * B ^ 3 + (277136640000000 : F) * B ^ 2 * d ^ 7 + -((177619392000000 : F) * B ^ 2 * d ^ 6 * g)) +
    (-((63093305376000000 : F) * B ^ 2 * d ^ 6) + (8880969600000 : F) * B ^ 2 * d ^ 5 * g ^ 2 + (4925054016000000 : F) * B ^ 2 * d ^ 5 * g + (1306885904928000000 : F) * B ^ 2 * d ^ 5 + (52488000000 : F) * B ^ 2 * d ^ 4 * g ^ 3 + -((78112641600000 : F) * B ^ 2 * d ^ 4 * g ^ 2) + -((55413786096000000 : F) * B ^ 2 * d ^ 4 * g) + -((11353820175288000000 : F) * B ^ 2 * d ^ 4)))) +
    (((-((944784000000 : F) * B ^ 2 * d ^ 3 * g ^ 3) + -((394759098720000 : F) * B ^ 2 * d ^ 3 * g ^ 2) + (323836053408000000 : F) * B ^ 2 * d ^ 3 * g + (51037123407753600000 : F) * B ^ 2 * d ^ 3 + (6377292000000 : F) * B ^ 2 * d ^ 2 * g ^ 3 + (6727150239120000 : F) * B ^ 2 * d ^ 2 * g ^ 2 + -((1034441403444000000 : F) * B ^ 2 * d ^ 2 * g) + -((123177875034198240000 : F) * B ^ 2 * d ^ 2)) +
    (-((19131876000000 : F) * B ^ 2 * d * g ^ 3) + -((26299442024640000 : F) * B ^ 2 * d * g ^ 2) + (1703904008436000000 : F) * B ^ 2 * d * g + (149478991764060960000 : F) * B ^ 2 * d + (21523360500000 : F) * B ^ 2 * g ^ 3 + (33738298050960000 : F) * B ^ 2 * g ^ 2 + -((1119774353373000000 : F) * B ^ 2 * g) + -((71301263973305760000 : F) * B ^ 2))) +
    (((12597120000000 : F) * B * d ^ 8 * g + (7381912320000000 : F) * B * d ^ 8 + -((3779136000000 : F) * B * d ^ 7 * g ^ 2) + -((939745152000000 : F) * B * d ^ 7 * g) + -((389855879712000000 : F) * B * d ^ 7) + (314928000000 : F) * B * d ^ 6 * g ^ 3 + (160928208000000 : F) * B * d ^ 6 * g ^ 2 + (31968761184000000 : F) * B * d ^ 6 * g) +
    (((6878535498864000000 : F) * B * d ^ 6 + -((12544632000000 : F) * B * d ^ 5 * g ^ 3) + -((2956921977600000 : F) * B * d ^ 5 * g ^ 2) + -((474169999507200000 : F) * B * d ^ 5 * g) + -((59645766284092800000 : F) * B * d ^ 5) + -((583200000 : F) * B * d ^ 4 * g ^ 5) + (209952000000 : F) * B * d ^ 4 * g ^ 4 + (184958964000000 : F) * B * d ^ 4 * g ^ 3) + ((28039994843040000 : F) * B * d ^ 4 * g ^ 2 + (3640725700372800000 : F) * B * d ^ 4 * g + (287002696860720000000 : F) * B * d ^ 4 + (10497600000 : F) * B * d ^ 3 * g ^ 5 + -((3779136000000 : F) * B * d ^ 3 * g ^ 4) + -((1364921571600000 : F) * B * d ^ 3 * g ^ 3) + -((149562273821760000 : F) * B * d ^ 3 * g ^ 2) + -((15645992261587200000 : F) * B * d ^ 3 * g)))))) +
    ((((-((789060428405743680000 : F) * B * d ^ 3) + -((70858800000 : F) * B * d ^ 2 * g ^ 5) + (25509168000000 : F) * B * d ^ 2 * g ^ 4 + (5448120555600000 : F) * B * d ^ 2 * g ^ 3 + (463402782717984000 : F) * B * d ^ 2 * g ^ 2 + (37809360379062000000 : F) * B * d ^ 2 * g + (1206110967573025440000 : F) * B * d ^ 2 + (212576400000 : F) * B * d * g ^ 5) +
    (-((76527504000000 : F) * B * d * g ^ 4) + -((11298010507200000 : F) * B * d * g ^ 3) + -((804760349528016000 : F) * B * d * g ^ 2) + -((47727950509807200000 : F) * B * d * g) + -((938243697536562912000 : F) * B * d) + -((239148450000 : F) * B * g ^ 5) + (86093442000000 : F) * B * g ^ 4 + (9583634985300000 : F) * B * g ^ 3)) +
    (((629484369056136000 : F) * B * g ^ 2 + (24465285334614600000 : F) * B * g + (284350766815560384000 : F) * B + -((251942400000000 : F) * d ^ 10) + (25194240000000 : F) * d ^ 9 * g + (31517994240000000 : F) * d ^ 9 + -((9447840000000 : F) * d ^ 8 * g ^ 2) + -((3920223744000000 : F) * d ^ 8 * g)) +
    (-((783943341984000000 : F) * d ^ 8) + (1994544000000 : F) * d ^ 7 * g ^ 3 + (260235504000000 : F) * d ^ 7 * g ^ 2 + (82718988480000000 : F) * d ^ 7 * g + (9025590416256000000 : F) * d ^ 7 + -((209952000000 : F) * d ^ 6 * g ^ 4) + -((8083152000000 : F) * d ^ 6 * g ^ 3) + -((2510574523200000 : F) * d ^ 6 * g ^ 2)))) +
    (((-((823451479488000000 : F) * d ^ 6 * g) + -((59689371256963200000 : F) * d ^ 6) + (7581600000 : F) * d ^ 5 * g ^ 5 + (1679616000000 : F) * d ^ 5 * g ^ 4 + -((321273799200000 : F) * d ^ 5 * g ^ 3) + (14244208836480000 : F) * d ^ 5 * g ^ 2 + (4811390391196800000 : F) * d ^ 5 * g + (242908161849820800000 : F) * d ^ 5) +
    (-((95936400000 : F) * d ^ 4 * g ^ 5) + (12702096000000 : F) * d ^ 4 * g ^ 4 + (3835502863200000 : F) * d ^ 4 * g ^ 3 + -((58852522077840000 : F) * d ^ 4 * g ^ 2) + -((17175162795284160000 : F) * d ^ 4 * g) + -((595264541092819200000 : F) * d ^ 4) + (213713640000 : F) * d ^ 3 * g ^ 5 + -((194090126400000 : F) * d ^ 3 * g ^ 4))) +
    ((-((17769728419200000 : F) * d ^ 3 * g ^ 3) + (155020671002880000 : F) * d ^ 3 * g ^ 2 + (35346862343913120000 : F) * d ^ 3 * g + (795164656173194880000 : F) * d ^ 3 + (1862405460000 : F) * d ^ 2 * g ^ 5 + (837763592400000 : F) * d ^ 2 * g ^ 4 + (39142653849720000 : F) * d ^ 2 * g ^ 3 + -((196238864397600000 : F) * d ^ 2 * g ^ 2)) +
    ((-((35549777437841520000 : F) * d ^ 2 * g) + -((488471946979850208000 : F) * d ^ 2) + -((10320584220000 : F) * d * g ^ 5) + -((1498025890800000 : F) * d * g ^ 4) + -((38543438769480000 : F) * d * g ^ 3) + (85915865879107200 : F) * d * g ^ 2 + (10729190370630960000 : F) * d * g + (73167823682565984000 : F) * d) + ((14603998680000 : F) * g ^ 5 + (898241578200000 : F) * g ^ 4 + (12708444292380000 : F) * g ^ 3 + (21280531077057600 : F) * g ^ 2 + (2059238619515160000 : F) * g + (24318179531409974400 : F)))))))
    unfold polyG2_2
    unfold cornerNum5 at h5
    unfold cornerNum4 at h4
    unfold cornerNum1 at h1
    linear_combination (5 * (2 * d - 9)) ^ 5 * (-((6 : F) * g)) ^ 2 * (-((1080 : F))) ^ 1 * h5 -
      (5 * (2 * d - 9)) ^ 5 * (-((6 : F) * g)) ^ 2 * qx_2 * h4 -
      (5 * (2 * d - 9)) ^ 5 * qt_2 * h1 - qb_2 * hpiv
  have hG2 : evalRadixTree 2 50 ![d, g] treeG2_2_p - evalRadixTree 2 50 ![d, g] treeG2_2_n = 0 := by
    rw [treeG2_2_eval]
    exact (mul_eq_zero.mp hG2_fac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 0 hg)) (pow_ne_zero 0 hd9))

  have hel1 := comb2_tree_identity ![d, g] b2_el1_cert
  rw [hG0, hG1, mul_zero, mul_zero, add_zero] at hel1
  have hP_ev := (mul_eq_zero.mp hel1.symm).resolve_left (b2_el1_G_ne hd9 hnum)
  rw [b2_P_tree_p, b2_P_tree_n, evalRadixTree_uni2 d g b2_Pp (by decide),
    evalRadixTree_uni2 d g b2_Pn (by decide)] at hP_ev
  have hel2 := comb2_tree_identity ![d, g] b2_el2_cert
  rw [hG0, hG2, mul_zero, mul_zero, add_zero] at hel2
  have hQ_ev := (mul_eq_zero.mp hel2.symm).resolve_left (b2_el2_G_ne hd9 hnum)
  rw [b2_Q_tree_p, b2_Q_tree_n, evalRadixTree_uni2 d g b2_Qp (by decide),
    evalRadixTree_uni2 d g b2_Qn (by decide)] at hQ_ev
  have hcast : (Int.castRingHom F).comp (Nat.castRingHom ℤ) = Nat.castRingHom F := by ext n; simp
  have hP_fin : (((toUniFlat b2_Pp).map (Nat.castRingHom ℤ) -
      (toUniFlat b2_Pn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval d = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast, Polynomial.eval_sub]
    exact hP_ev
  have hQ_fin : (((toUniFlat b2_Qp).map (Nat.castRingHom ℤ) -
      (toUniFlat b2_Qn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval d = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast, Polynomial.eval_sub]
    exact hQ_ev
  exact no_common_root_sparse_mod101 b2_cert d hP_fin hQ_fin

def fgpiv_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,18), (0,1,0,0,0,300), (0,0,1,0,0,270), (1,0,0,0,1,1)]
def fgpiv_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,2,0,0,0,180), (0,1,1,0,0,60)]
def fgpiv_t5p : BlockTree := (BlockTree.leaf 0 [(0, 0x12), (20, 0x12c), (400, 0x10e), (160001, 0x1)])
def fgpiv_t5n : BlockTree := (BlockTree.leaf 40 [(0, 0xb4), (380, 0x3c)])
lemma fgpiv_same5p : checkSameTree (2 ^ 32) fgpiv_t5p (BlockTree.leaf 0 (monom5ToFlat 20 fgpiv_m5p)) = true := by decide +kernel
lemma fgpiv_same5n : checkSameTree (2 ^ 32) fgpiv_t5n (BlockTree.leaf 0 (monom5ToFlat 20 fgpiv_m5n)) = true := by decide +kernel
lemma fgpiv_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n =
    -((60 : F) * B * d) + (270 : F) * B + -((180 : F) * d ^ 2) + (300 : F) * d + f * g + (18 : F) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] fgpiv_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] fgpiv_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g fgpiv_m5p (by decide),
      evalRadixFlat_monom5 f d B t g fgpiv_m5n (by decide)]
  simp only [fgpiv_m5p, fgpiv_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

lemma c5_nx_eq_zero {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h4 : cornerNum4 B d f g t x u = 0) (h5 : cornerNum5 B d f g t x u = 0) :
    (((((324 : F) * B ^ 4 + -((40824 : F) * B ^ 3 * d) + -((594 : F) * B ^ 3 * f) + (5022 : F) * B ^ 3 * g + (664632 : F) * B ^ 3 + -((16200 : F) * B ^ 2 * d ^ 3) + (1620 : F) * B ^ 2 * d ^ 2 * g + -((1199772 : F) * B ^ 2 * d ^ 2)) +
    (((29268 : F) * B ^ 2 * d * f + (110160 : F) * B ^ 2 * d * g + (3240 : F) * B ^ 2 * d * t + (7602876 : F) * B ^ 2 * d + (180 : F) * B ^ 2 * f ^ 2 + -((2970 : F) * B ^ 2 * f * g) + -((236178 : F) * B ^ 2 * f) + -((3 : F) * B ^ 2 * g ^ 3)) +
    (-((1080 : F) * B ^ 2 * g ^ 2) + -((197640 : F) * B ^ 2 * g) + (32076 : F) * B ^ 2 * t + -((5662908 : F) * B ^ 2) + (35640 : F) * B * d ^ 4 + (1080 : F) * B * d ^ 3 * f + -((3062880 : F) * B * d ^ 3) + -((54 : F) * B * d ^ 2 * f * g)))) +
    (((260820 : F) * B * d ^ 2 * f + -((648 : F) * B * d ^ 2 * g ^ 2) + (287280 : F) * B * d ^ 2 * g + (9720 : F) * B * d ^ 2 * t + (11239560 : F) * B * d ^ 2 + -((4320 : F) * B * d * f ^ 2) + -((22518 : F) * B * d * f * g) + -((1313820 : F) * B * d * f)) +
    (((30 : F) * B * d * g ^ 3 + -((8856 : F) * B * d * g ^ 2) + -((6480 : F) * B * d * g * t) + -((466884 : F) * B * d * g) + (210600 : F) * B * d * t + -((5675400 : F) * B * d) + -((15 : F) * B * f ^ 3) + (369 : F) * B * f ^ 2 * g) +
    ((22500 : F) * B * f ^ 2 + (288 : F) * B * f * g ^ 2 + -((54 : F) * B * f * g * t) + (31986 : F) * B * f * g + (778086 : F) * B * f + (183 : F) * B * g ^ 3 + (432 : F) * B * g ^ 2 * t + (11052 : F) * B * g ^ 2)))) +
    ((((16200 : F) * B * g * t + (137988 : F) * B * g + -((3240 : F) * B * t ^ 2) + -((122472 : F) * B * t) + -((483780 : F) * B) + (16848 : F) * d ^ 5 + -((864 : F) * d ^ 4 * f) + -((864 : F) * d ^ 4 * g)) +
    ((-((545400 : F) * d ^ 4) + (36 : F) * d ^ 3 * f * g + (119664 : F) * d ^ 3 * f + (8064 : F) * d ^ 3 * g + -((6480 : F) * d ^ 3 * t) + (1169208 : F) * d ^ 3 + -((6912 : F) * d ^ 2 * f ^ 2) + -((2970 : F) * d ^ 2 * f * g)) +
    (-((3888 : F) * d ^ 2 * f * t) + -((367524 : F) * d ^ 2 * f) + -((3888 : F) * d ^ 2 * g * t) + -((4644 : F) * d ^ 2 * g) + (68040 : F) * d ^ 2 * t + -((264492 : F) * d ^ 2) + (150 : F) * d * f ^ 3 + (234 : F) * d * f ^ 2 * g))) +
    ((((25416 : F) * d * f ^ 2 + (540 : F) * d * f * g * t + (5742 : F) * d * f * g + -((14256 : F) * d * f * t) + (208296 : F) * d * f + (3024 : F) * d * g * t + -((2520 : F) * d * g) + -((19440 : F) * d * t ^ 2)) +
    ((11664 : F) * d * t + (28092 : F) * d + -((8 : F) * f ^ 3 * g) + -((309 : F) * f ^ 3) + -((489 : F) * f ^ 2 * g) + -((432 : F) * f ^ 2 * t) + -((17028 : F) * f ^ 2) + (702 : F) * f * g * t)) +
    (((48 : F) * f * g + (1296 : F) * f * t ^ 2 + (33912 : F) * f * t + -((4626 : F) * f) + (1296 : F) * g * t ^ 2 + -((1080 : F) * g * t) + -((442 : F) * g) + (16200 : F) * t ^ 2) +
    (-((18900 : F) * t) + -((27852 : F))))))) = 0 := by
  have hfac : (-540 : F) * ((((((324 : F) * B ^ 4 + -((40824 : F) * B ^ 3 * d) + -((594 : F) * B ^ 3 * f) + (5022 : F) * B ^ 3 * g + (664632 : F) * B ^ 3 + -((16200 : F) * B ^ 2 * d ^ 3) + (1620 : F) * B ^ 2 * d ^ 2 * g + -((1199772 : F) * B ^ 2 * d ^ 2)) +
    (((29268 : F) * B ^ 2 * d * f + (110160 : F) * B ^ 2 * d * g + (3240 : F) * B ^ 2 * d * t + (7602876 : F) * B ^ 2 * d + (180 : F) * B ^ 2 * f ^ 2 + -((2970 : F) * B ^ 2 * f * g) + -((236178 : F) * B ^ 2 * f) + -((3 : F) * B ^ 2 * g ^ 3)) +
    (-((1080 : F) * B ^ 2 * g ^ 2) + -((197640 : F) * B ^ 2 * g) + (32076 : F) * B ^ 2 * t + -((5662908 : F) * B ^ 2) + (35640 : F) * B * d ^ 4 + (1080 : F) * B * d ^ 3 * f + -((3062880 : F) * B * d ^ 3) + -((54 : F) * B * d ^ 2 * f * g)))) +
    (((260820 : F) * B * d ^ 2 * f + -((648 : F) * B * d ^ 2 * g ^ 2) + (287280 : F) * B * d ^ 2 * g + (9720 : F) * B * d ^ 2 * t + (11239560 : F) * B * d ^ 2 + -((4320 : F) * B * d * f ^ 2) + -((22518 : F) * B * d * f * g) + -((1313820 : F) * B * d * f)) +
    (((30 : F) * B * d * g ^ 3 + -((8856 : F) * B * d * g ^ 2) + -((6480 : F) * B * d * g * t) + -((466884 : F) * B * d * g) + (210600 : F) * B * d * t + -((5675400 : F) * B * d) + -((15 : F) * B * f ^ 3) + (369 : F) * B * f ^ 2 * g) +
    ((22500 : F) * B * f ^ 2 + (288 : F) * B * f * g ^ 2 + -((54 : F) * B * f * g * t) + (31986 : F) * B * f * g + (778086 : F) * B * f + (183 : F) * B * g ^ 3 + (432 : F) * B * g ^ 2 * t + (11052 : F) * B * g ^ 2)))) +
    ((((16200 : F) * B * g * t + (137988 : F) * B * g + -((3240 : F) * B * t ^ 2) + -((122472 : F) * B * t) + -((483780 : F) * B) + (16848 : F) * d ^ 5 + -((864 : F) * d ^ 4 * f) + -((864 : F) * d ^ 4 * g)) +
    ((-((545400 : F) * d ^ 4) + (36 : F) * d ^ 3 * f * g + (119664 : F) * d ^ 3 * f + (8064 : F) * d ^ 3 * g + -((6480 : F) * d ^ 3 * t) + (1169208 : F) * d ^ 3 + -((6912 : F) * d ^ 2 * f ^ 2) + -((2970 : F) * d ^ 2 * f * g)) +
    (-((3888 : F) * d ^ 2 * f * t) + -((367524 : F) * d ^ 2 * f) + -((3888 : F) * d ^ 2 * g * t) + -((4644 : F) * d ^ 2 * g) + (68040 : F) * d ^ 2 * t + -((264492 : F) * d ^ 2) + (150 : F) * d * f ^ 3 + (234 : F) * d * f ^ 2 * g))) +
    ((((25416 : F) * d * f ^ 2 + (540 : F) * d * f * g * t + (5742 : F) * d * f * g + -((14256 : F) * d * f * t) + (208296 : F) * d * f + (3024 : F) * d * g * t + -((2520 : F) * d * g) + -((19440 : F) * d * t ^ 2)) +
    ((11664 : F) * d * t + (28092 : F) * d + -((8 : F) * f ^ 3 * g) + -((309 : F) * f ^ 3) + -((489 : F) * f ^ 2 * g) + -((432 : F) * f ^ 2 * t) + -((17028 : F) * f ^ 2) + (702 : F) * f * g * t)) +
    (((48 : F) * f * g + (1296 : F) * f * t ^ 2 + (33912 : F) * f * t + -((4626 : F) * f) + (1296 : F) * g * t ^ 2 + -((1080 : F) * g * t) + -((442 : F) * g) + (16200 : F) * t ^ 2) +
    (-((18900 : F) * t) + -((27852 : F)))))))) = 0 := by
    let sl5 : F := -((1620 : F) * B) + -((9720 : F) * d) + (8100 : F)
    unfold cornerNum5 at h5; unfold cornerNum4 at h4
    linear_combination (1080 : F) * h5 + sl5 * h4
  exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)

lemma c76_nx_eq_zero {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h4 : cornerNum4 B d f g t x u = 0)
    (h6 : cornerNum6 B d f g t x u = 0) (h7 : cornerNum7 B d f g t x u = 0) :
    ((((((9720 : F) * B ^ 4 * d * g + (174960 : F) * B ^ 4 * f + (1644300 : F) * B ^ 4 * g + -((9720 : F) * B ^ 3 * d ^ 2 * f) + -((1558440 : F) * B ^ 3 * d ^ 2 * g) + -((17820 : F) * B ^ 3 * d * f * g) + -((732240 : F) * B ^ 3 * d * f) + (390420 : F) * B ^ 3 * d * g ^ 2) +
    (((34003800 : F) * B ^ 3 * d * g + -((133380 : F) * B ^ 3 * f ^ 2) + -((385830 : F) * B ^ 3 * f * g) + (25674300 : F) * B ^ 3 * f + -((16200 : F) * B ^ 3 * g ^ 3) + -((1828170 : F) * B ^ 3 * g ^ 2) + (239760 : F) * B ^ 3 * g * t + -((47318472 : F) * B ^ 3 * g)) + (-((486000 : F) * B ^ 2 * d ^ 4 * g) + (1866240 : F) * B ^ 2 * d ^ 3 * f + (48600 : F) * B ^ 2 * d ^ 3 * g ^ 2 + -((15532560 : F) * B ^ 2 * d ^ 3 * g) + (17820 : F) * B ^ 2 * d ^ 2 * f ^ 2 + -((171720 : F) * B ^ 2 * d ^ 2 * f * g) + -((53981640 : F) * B ^ 2 * d ^ 2 * f) + (3013200 : F) * B ^ 2 * d ^ 2 * g ^ 2))) +
    ((((97200 : F) * B ^ 2 * d ^ 2 * g * t + (128665260 : F) * B ^ 2 * d ^ 2 * g + (5400 : F) * B ^ 2 * d * f ^ 2 * g + (1298700 : F) * B ^ 2 * d * f ^ 2 + -((56700 : F) * B ^ 2 * d * f * g ^ 2) + -((961200 : F) * B ^ 2 * d * f * g) + -((1017360 : F) * B ^ 2 * d * f * t) + (262610640 : F) * B ^ 2 * d * f) + (-((90 : F) * B ^ 2 * d * g ^ 4) + -((153900 : F) * B ^ 2 * d * g ^ 3) + -((11094300 : F) * B ^ 2 * d * g ^ 2) + (3402000 : F) * B ^ 2 * d * g * t + -((157788324 : F) * B ^ 2 * d * g) + (36360 : F) * B ^ 2 * f ^ 3 + -((97200 : F) * B ^ 2 * f ^ 2 * g) + -((12382830 : F) * B ^ 2 * f ^ 2))) +
    (((2010 : F) * B ^ 2 * f * g ^ 3 + (217350 : F) * B ^ 2 * f * g ^ 2 + -((253368 : F) * B ^ 2 * f * g) + (5725080 : F) * B ^ 2 * f * t + -((147396060 : F) * B ^ 2 * f) + (2805 : F) * B ^ 2 * g ^ 4 + (247500 : F) * B ^ 2 * g ^ 3 + -((64800 : F) * B ^ 2 * g ^ 2 * t)) + ((5849820 : F) * B ^ 2 * g ^ 2 + -((4544100 : F) * B ^ 2 * g * t) + (13103964 : F) * B ^ 2 * g + (486000 : F) * B * d ^ 5 * f + -((401760 : F) * B * d ^ 5 * g) + -((16200 : F) * B * d ^ 4 * f * g) + (7079400 : F) * B * d ^ 4 * f + (7560 : F) * B * d ^ 4 * g ^ 2)))) +
    (((-((12830400 : F) * B * d ^ 4 * g) + -((572400 : F) * B * d ^ 3 * f ^ 2) + -((1620 : F) * B * d ^ 3 * f * g ^ 2) + -((302400 : F) * B * d ^ 3 * f * g) + -((97200 : F) * B * d ^ 3 * f * t) + -((72084600 : F) * B * d ^ 3 * f) + (1800 : F) * B * d ^ 3 * g ^ 3 + (1898640 : F) * B * d ^ 3 * g ^ 2) +
    (((64800 : F) * B * d ^ 3 * g * t + (58514400 : F) * B * d ^ 3 * g + -((5400 : F) * B * d ^ 2 * f ^ 3) + (109080 : F) * B * d ^ 2 * f ^ 2 * g + (10800000 : F) * B * d ^ 2 * f ^ 2 + (90 : F) * B * d ^ 2 * f * g ^ 3 + -((126630 : F) * B * d ^ 2 * f * g ^ 2) + -((2286900 : F) * B * d ^ 2 * f * g)) + (-((8699400 : F) * B * d ^ 2 * f * t) + (163162620 : F) * B * d ^ 2 * f + -((90 : F) * B * d ^ 2 * g ^ 4) + -((40500 : F) * B * d ^ 2 * g ^ 3) + -((38880 : F) * B * d ^ 2 * g ^ 2 * t) + -((3446820 : F) * B * d ^ 2 * g ^ 2) + (9169200 : F) * B * d ^ 2 * g * t + -((34947720 : F) * B * d ^ 2 * g)))) +
    (((-((450 : F) * B * d * f ^ 3 * g) + -((132300 : F) * B * d * f ^ 3) + (270 : F) * B * d * f ^ 2 * g ^ 2 + -((630540 : F) * B * d * f ^ 2 * g) + (388800 : F) * B * d * f ^ 2 * t + -((41169600 : F) * B * d * f ^ 2) + (1890 : F) * B * d * f * g ^ 3 + -((1620 : F) * B * d * f * g ^ 2 * t)) + ((345150 : F) * B * d * f * g ^ 2 + (64800 : F) * B * d * f * g * t + (7079040 : F) * B * d * f * g + (38264400 : F) * B * d * f * t + (73769940 : F) * B * d * f + (150 : F) * B * d * g ^ 4 + (4320 : F) * B * d * g ^ 3 * t + (46800 : F) * B * d * g ^ 3)) +
    ((-((531360 : F) * B * d * g ^ 2 * t) + (1412280 : F) * B * d * g ^ 2 + -((97200 : F) * B * d * g * t ^ 2) + -((14132880 : F) * B * d * g * t) + -((5067000 : F) * B * d * g) + -((4350 : F) * B * f ^ 4) + (13995 : F) * B * f ^ 3 * g + (1249200 : F) * B * f ^ 3) + (-((40 : F) * B * f ^ 2 * g ^ 3) + -((4095 : F) * B * f ^ 2 * g ^ 2) + -((17820 : F) * B * f ^ 2 * g * t) + (371790 : F) * B * f ^ 2 * g + -((1458000 : F) * B * f ^ 2 * t) + (11394000 : F) * B * f ^ 2 + -((3185 : F) * B * f * g ^ 3) + (11610 : F) * B * f * g ^ 2 * t))))) +
    ((((-((161910 : F) * B * f * g ^ 2) + -((162000 : F) * B * f * g * t) + -((3667140 : F) * B * f * g) + (32400 : F) * B * f * t ^ 2 + -((20698740 : F) * B * f * t) + -((71139480 : F) * B * f) + (9 : F) * B * g ^ 4 + (15120 : F) * B * g ^ 3 * t) +
    ((-((4260 : F) * B * g ^ 3) + (12960 : F) * B * g ^ 2 * t ^ 2 + (663120 : F) * B * g ^ 2 * t + -((255600 : F) * B * g ^ 2) + (243000 : F) * B * g * t ^ 2 + (5000400 : F) * B * g * t + -((3312180 : F) * B * g) + (498960 : F) * d ^ 6 * f) + (-((498960 : F) * d ^ 6 * g) + -((32400 : F) * d ^ 5 * f ^ 2) + -((2585520 : F) * d ^ 5 * f) + (32400 : F) * d ^ 5 * g ^ 2 + (3557520 : F) * d ^ 5 * g + (1620 : F) * d ^ 4 * f ^ 2 * g + -((59400 : F) * d ^ 4 * f ^ 2) + -((1620 : F) * d ^ 4 * f * g ^ 2)))) +
    (((-((401760 : F) * d ^ 4 * f * g) + -((71280 : F) * d ^ 4 * f * t) + (3607200 : F) * d ^ 4 * f + -((135000 : F) * d ^ 4 * g ^ 2) + (71280 : F) * d ^ 4 * g * t + -((6639840 : F) * d ^ 4 * g) + (5400 : F) * d ^ 3 * f ^ 3 + (51480 : F) * d ^ 3 * f ^ 2 * g) + ((2187000 : F) * d ^ 3 * f ^ 2 + (7560 : F) * d ^ 3 * f * g ^ 2 + (725040 : F) * d ^ 3 * f * g + -((4950720 : F) * d ^ 3 * f * t) + (451440 : F) * d ^ 3 * f + (122040 : F) * d ^ 3 * g ^ 2 + -((82080 : F) * d ^ 3 * g * t) + (2103840 : F) * d ^ 3 * g)) +
    (((450 : F) * d ^ 2 * f ^ 4 + -((2640 : F) * d ^ 2 * f ^ 3 * g) + -((185220 : F) * d ^ 2 * f ^ 3) + (270 : F) * d ^ 2 * f ^ 2 * g ^ 2 + (1620 : F) * d ^ 2 * f ^ 2 * g * t + -((136170 : F) * d ^ 2 * f ^ 2 * g) + (842400 : F) * d ^ 2 * f ^ 2 * t + -((6986520 : F) * d ^ 2 * f ^ 2)) + (-((1620 : F) * d ^ 2 * f * g ^ 2 * t) + -((6858 : F) * d ^ 2 * f * g ^ 2) + (38880 : F) * d ^ 2 * f * g * t + -((51840 : F) * d ^ 2 * f * g) + (58320 : F) * d ^ 2 * f * t ^ 2 + (10180080 : F) * d ^ 2 * f * t + (5762700 : F) * d ^ 2 * f + (27000 : F) * d ^ 2 * g ^ 2)))) +
    (((-((58320 : F) * d ^ 2 * g * t ^ 2) + (265680 : F) * d ^ 2 * g * t + (1293060 : F) * d ^ 2 * g + -((1950 : F) * d * f ^ 4) + (10320 : F) * d * f ^ 3 * g + -((21600 : F) * d * f ^ 3 * t) + (803160 : F) * d * f ^ 3 + -((450 : F) * d * f ^ 2 * g ^ 2)) +
    ((-((25380 : F) * d * f ^ 2 * g * t) + (90270 : F) * d * f ^ 2 * g + -((2030400 : F) * d * f ^ 2 * t) + (1779120 : F) * d * f ^ 2 + (2700 : F) * d * f * g ^ 2 * t + -((2286 : F) * d * f * g ^ 2) + -((30240 : F) * d * f * g * t) + -((4680 : F) * d * f * g)) + ((408240 : F) * d * f * t ^ 2 + -((3306960 : F) * d * f * t) + (5518860 : F) * d * f + -((3528 : F) * d * g ^ 2) + (45360 : F) * d * g * t ^ 2 + -((43200 : F) * d * g * t) + -((6540 : F) * d * g) + (200 : F) * f ^ 5))) +
    (((-((40 : F) * f ^ 4 * g) + -((17645 : F) * f ^ 4) + (480 : F) * f ^ 3 * g * t + -((9880 : F) * f ^ 3 * g) + (38880 : F) * f ^ 3 * t + -((233520 : F) * f ^ 3) + -((27 : F) * f ^ 2 * g ^ 2) + (28710 : F) * f ^ 2 * g * t) + (-((9900 : F) * f ^ 2 * g) + (952560 : F) * f ^ 2 * t + -((377090 : F) * f ^ 2) + (162 : F) * f * g ^ 2 * t + -((108 : F) * f * g ^ 2) + -((12960 : F) * f * g * t ^ 2) + (10800 : F) * f * g * t + -((39680 : F) * f * g))) +
    ((-((12960 : F) * f * t ^ 3) + -((670680 : F) * f * t ^ 2) + (393660 : F) * f * t + -((1117900 : F) * f) + -((270 : F) * g ^ 2) + (12960 : F) * g * t ^ 3 + -((16200 : F) * g * t ^ 2) + (3156 : F) * g * t) + (-((18260 : F) * g))))))) = 0 := by
  have hc76 : (1 : F) * f * cornerNum7 B d f g t x u - (1 : F) * g * cornerNum6 B d f g t x u = 0 := by
    rw [h6, h7]; ring
  have hfac : (54 : F) * (((((((9720 : F) * B ^ 4 * d * g + (174960 : F) * B ^ 4 * f + (1644300 : F) * B ^ 4 * g + -((9720 : F) * B ^ 3 * d ^ 2 * f) + -((1558440 : F) * B ^ 3 * d ^ 2 * g) + -((17820 : F) * B ^ 3 * d * f * g) + -((732240 : F) * B ^ 3 * d * f) + (390420 : F) * B ^ 3 * d * g ^ 2) +
    (((34003800 : F) * B ^ 3 * d * g + -((133380 : F) * B ^ 3 * f ^ 2) + -((385830 : F) * B ^ 3 * f * g) + (25674300 : F) * B ^ 3 * f + -((16200 : F) * B ^ 3 * g ^ 3) + -((1828170 : F) * B ^ 3 * g ^ 2) + (239760 : F) * B ^ 3 * g * t + -((47318472 : F) * B ^ 3 * g)) + (-((486000 : F) * B ^ 2 * d ^ 4 * g) + (1866240 : F) * B ^ 2 * d ^ 3 * f + (48600 : F) * B ^ 2 * d ^ 3 * g ^ 2 + -((15532560 : F) * B ^ 2 * d ^ 3 * g) + (17820 : F) * B ^ 2 * d ^ 2 * f ^ 2 + -((171720 : F) * B ^ 2 * d ^ 2 * f * g) + -((53981640 : F) * B ^ 2 * d ^ 2 * f) + (3013200 : F) * B ^ 2 * d ^ 2 * g ^ 2))) +
    ((((97200 : F) * B ^ 2 * d ^ 2 * g * t + (128665260 : F) * B ^ 2 * d ^ 2 * g + (5400 : F) * B ^ 2 * d * f ^ 2 * g + (1298700 : F) * B ^ 2 * d * f ^ 2 + -((56700 : F) * B ^ 2 * d * f * g ^ 2) + -((961200 : F) * B ^ 2 * d * f * g) + -((1017360 : F) * B ^ 2 * d * f * t) + (262610640 : F) * B ^ 2 * d * f) + (-((90 : F) * B ^ 2 * d * g ^ 4) + -((153900 : F) * B ^ 2 * d * g ^ 3) + -((11094300 : F) * B ^ 2 * d * g ^ 2) + (3402000 : F) * B ^ 2 * d * g * t + -((157788324 : F) * B ^ 2 * d * g) + (36360 : F) * B ^ 2 * f ^ 3 + -((97200 : F) * B ^ 2 * f ^ 2 * g) + -((12382830 : F) * B ^ 2 * f ^ 2))) +
    (((2010 : F) * B ^ 2 * f * g ^ 3 + (217350 : F) * B ^ 2 * f * g ^ 2 + -((253368 : F) * B ^ 2 * f * g) + (5725080 : F) * B ^ 2 * f * t + -((147396060 : F) * B ^ 2 * f) + (2805 : F) * B ^ 2 * g ^ 4 + (247500 : F) * B ^ 2 * g ^ 3 + -((64800 : F) * B ^ 2 * g ^ 2 * t)) + ((5849820 : F) * B ^ 2 * g ^ 2 + -((4544100 : F) * B ^ 2 * g * t) + (13103964 : F) * B ^ 2 * g + (486000 : F) * B * d ^ 5 * f + -((401760 : F) * B * d ^ 5 * g) + -((16200 : F) * B * d ^ 4 * f * g) + (7079400 : F) * B * d ^ 4 * f + (7560 : F) * B * d ^ 4 * g ^ 2)))) +
    (((-((12830400 : F) * B * d ^ 4 * g) + -((572400 : F) * B * d ^ 3 * f ^ 2) + -((1620 : F) * B * d ^ 3 * f * g ^ 2) + -((302400 : F) * B * d ^ 3 * f * g) + -((97200 : F) * B * d ^ 3 * f * t) + -((72084600 : F) * B * d ^ 3 * f) + (1800 : F) * B * d ^ 3 * g ^ 3 + (1898640 : F) * B * d ^ 3 * g ^ 2) +
    (((64800 : F) * B * d ^ 3 * g * t + (58514400 : F) * B * d ^ 3 * g + -((5400 : F) * B * d ^ 2 * f ^ 3) + (109080 : F) * B * d ^ 2 * f ^ 2 * g + (10800000 : F) * B * d ^ 2 * f ^ 2 + (90 : F) * B * d ^ 2 * f * g ^ 3 + -((126630 : F) * B * d ^ 2 * f * g ^ 2) + -((2286900 : F) * B * d ^ 2 * f * g)) + (-((8699400 : F) * B * d ^ 2 * f * t) + (163162620 : F) * B * d ^ 2 * f + -((90 : F) * B * d ^ 2 * g ^ 4) + -((40500 : F) * B * d ^ 2 * g ^ 3) + -((38880 : F) * B * d ^ 2 * g ^ 2 * t) + -((3446820 : F) * B * d ^ 2 * g ^ 2) + (9169200 : F) * B * d ^ 2 * g * t + -((34947720 : F) * B * d ^ 2 * g)))) +
    (((-((450 : F) * B * d * f ^ 3 * g) + -((132300 : F) * B * d * f ^ 3) + (270 : F) * B * d * f ^ 2 * g ^ 2 + -((630540 : F) * B * d * f ^ 2 * g) + (388800 : F) * B * d * f ^ 2 * t + -((41169600 : F) * B * d * f ^ 2) + (1890 : F) * B * d * f * g ^ 3 + -((1620 : F) * B * d * f * g ^ 2 * t)) + ((345150 : F) * B * d * f * g ^ 2 + (64800 : F) * B * d * f * g * t + (7079040 : F) * B * d * f * g + (38264400 : F) * B * d * f * t + (73769940 : F) * B * d * f + (150 : F) * B * d * g ^ 4 + (4320 : F) * B * d * g ^ 3 * t + (46800 : F) * B * d * g ^ 3)) +
    ((-((531360 : F) * B * d * g ^ 2 * t) + (1412280 : F) * B * d * g ^ 2 + -((97200 : F) * B * d * g * t ^ 2) + -((14132880 : F) * B * d * g * t) + -((5067000 : F) * B * d * g) + -((4350 : F) * B * f ^ 4) + (13995 : F) * B * f ^ 3 * g + (1249200 : F) * B * f ^ 3) + (-((40 : F) * B * f ^ 2 * g ^ 3) + -((4095 : F) * B * f ^ 2 * g ^ 2) + -((17820 : F) * B * f ^ 2 * g * t) + (371790 : F) * B * f ^ 2 * g + -((1458000 : F) * B * f ^ 2 * t) + (11394000 : F) * B * f ^ 2 + -((3185 : F) * B * f * g ^ 3) + (11610 : F) * B * f * g ^ 2 * t))))) +
    ((((-((161910 : F) * B * f * g ^ 2) + -((162000 : F) * B * f * g * t) + -((3667140 : F) * B * f * g) + (32400 : F) * B * f * t ^ 2 + -((20698740 : F) * B * f * t) + -((71139480 : F) * B * f) + (9 : F) * B * g ^ 4 + (15120 : F) * B * g ^ 3 * t) +
    ((-((4260 : F) * B * g ^ 3) + (12960 : F) * B * g ^ 2 * t ^ 2 + (663120 : F) * B * g ^ 2 * t + -((255600 : F) * B * g ^ 2) + (243000 : F) * B * g * t ^ 2 + (5000400 : F) * B * g * t + -((3312180 : F) * B * g) + (498960 : F) * d ^ 6 * f) + (-((498960 : F) * d ^ 6 * g) + -((32400 : F) * d ^ 5 * f ^ 2) + -((2585520 : F) * d ^ 5 * f) + (32400 : F) * d ^ 5 * g ^ 2 + (3557520 : F) * d ^ 5 * g + (1620 : F) * d ^ 4 * f ^ 2 * g + -((59400 : F) * d ^ 4 * f ^ 2) + -((1620 : F) * d ^ 4 * f * g ^ 2)))) +
    (((-((401760 : F) * d ^ 4 * f * g) + -((71280 : F) * d ^ 4 * f * t) + (3607200 : F) * d ^ 4 * f + -((135000 : F) * d ^ 4 * g ^ 2) + (71280 : F) * d ^ 4 * g * t + -((6639840 : F) * d ^ 4 * g) + (5400 : F) * d ^ 3 * f ^ 3 + (51480 : F) * d ^ 3 * f ^ 2 * g) + ((2187000 : F) * d ^ 3 * f ^ 2 + (7560 : F) * d ^ 3 * f * g ^ 2 + (725040 : F) * d ^ 3 * f * g + -((4950720 : F) * d ^ 3 * f * t) + (451440 : F) * d ^ 3 * f + (122040 : F) * d ^ 3 * g ^ 2 + -((82080 : F) * d ^ 3 * g * t) + (2103840 : F) * d ^ 3 * g)) +
    (((450 : F) * d ^ 2 * f ^ 4 + -((2640 : F) * d ^ 2 * f ^ 3 * g) + -((185220 : F) * d ^ 2 * f ^ 3) + (270 : F) * d ^ 2 * f ^ 2 * g ^ 2 + (1620 : F) * d ^ 2 * f ^ 2 * g * t + -((136170 : F) * d ^ 2 * f ^ 2 * g) + (842400 : F) * d ^ 2 * f ^ 2 * t + -((6986520 : F) * d ^ 2 * f ^ 2)) + (-((1620 : F) * d ^ 2 * f * g ^ 2 * t) + -((6858 : F) * d ^ 2 * f * g ^ 2) + (38880 : F) * d ^ 2 * f * g * t + -((51840 : F) * d ^ 2 * f * g) + (58320 : F) * d ^ 2 * f * t ^ 2 + (10180080 : F) * d ^ 2 * f * t + (5762700 : F) * d ^ 2 * f + (27000 : F) * d ^ 2 * g ^ 2)))) +
    (((-((58320 : F) * d ^ 2 * g * t ^ 2) + (265680 : F) * d ^ 2 * g * t + (1293060 : F) * d ^ 2 * g + -((1950 : F) * d * f ^ 4) + (10320 : F) * d * f ^ 3 * g + -((21600 : F) * d * f ^ 3 * t) + (803160 : F) * d * f ^ 3 + -((450 : F) * d * f ^ 2 * g ^ 2)) +
    ((-((25380 : F) * d * f ^ 2 * g * t) + (90270 : F) * d * f ^ 2 * g + -((2030400 : F) * d * f ^ 2 * t) + (1779120 : F) * d * f ^ 2 + (2700 : F) * d * f * g ^ 2 * t + -((2286 : F) * d * f * g ^ 2) + -((30240 : F) * d * f * g * t) + -((4680 : F) * d * f * g)) + ((408240 : F) * d * f * t ^ 2 + -((3306960 : F) * d * f * t) + (5518860 : F) * d * f + -((3528 : F) * d * g ^ 2) + (45360 : F) * d * g * t ^ 2 + -((43200 : F) * d * g * t) + -((6540 : F) * d * g) + (200 : F) * f ^ 5))) +
    (((-((40 : F) * f ^ 4 * g) + -((17645 : F) * f ^ 4) + (480 : F) * f ^ 3 * g * t + -((9880 : F) * f ^ 3 * g) + (38880 : F) * f ^ 3 * t + -((233520 : F) * f ^ 3) + -((27 : F) * f ^ 2 * g ^ 2) + (28710 : F) * f ^ 2 * g * t) + (-((9900 : F) * f ^ 2 * g) + (952560 : F) * f ^ 2 * t + -((377090 : F) * f ^ 2) + (162 : F) * f * g ^ 2 * t + -((108 : F) * f * g ^ 2) + -((12960 : F) * f * g * t ^ 2) + (10800 : F) * f * g * t + -((39680 : F) * f * g))) +
    ((-((12960 : F) * f * t ^ 3) + -((670680 : F) * f * t ^ 2) + (393660 : F) * f * t + -((1117900 : F) * f) + -((270 : F) * g ^ 2) + (12960 : F) * g * t ^ 3 + -((16200 : F) * g * t ^ 2) + (3156 : F) * g * t) + (-((18260 : F) * g)))))))) = 0 := by
    let sl76 : F := (((4860 : F) * B * d * g + (17820 : F) * B * f + -((2430 : F) * B * g) + -((4860 : F) * d ^ 2 * f) + (4860 : F) * d ^ 2 * g + (30780 : F) * d * f + -((8100 : F) * d * g) + -((1080 : F) * f ^ 2)) +
  (-((19170 : F) * f) + -((486 : F) * g)))
    unfold cornerNum6 cornerNum7 at hc76; unfold cornerNum4 at h4
    linear_combination (1080 : F) * hc76 + sl76 * h4
  exact (mul_eq_zero.mp hfac).resolve_left (by norm_num)

def in_sg0_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,10), (1,0,0,0,0,4), (2,0,0,0,0,1), (1,1,0,0,0,18), (0,3,0,0,0,120), (0,0,1,0,0,510), (1,0,1,0,0,30), (0,2,1,0,0,180)]
def in_sg0_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,1,0,0,0,36), (0,2,0,0,0,300), (1,2,0,0,0,6), (0,1,1,0,0,1620), (0,0,2,0,0,330), (1,0,0,1,0,6), (0,0,1,0,2,1)]
def in_sg0_t5p : BlockTree := (BlockTree.leaf 0 [(0, 0xa), (1, 0x4), (2, 0x1), (21, 0x12), (60, 0x78), (400, 0x1fe), (401, 0x1e), (440, 0xb4)])
def in_sg0_t5n : BlockTree := (BlockTree.leaf 20 [(0, 0x24), (20, 0x12c), (21, 0x6), (400, 0x654), (780, 0x14a), (7981, 0x6), (320380, 0x1)])
lemma in_sg0_same5p : checkSameTree (2 ^ 32) in_sg0_t5p (BlockTree.leaf 0 (monom5ToFlat 20 in_sg0_m5p)) = true := by decide +kernel
lemma in_sg0_same5n : checkSameTree (2 ^ 32) in_sg0_t5n (BlockTree.leaf 0 (monom5ToFlat 20 in_sg0_m5n)) = true := by decide +kernel
lemma in_sg0_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5n =
    ((-((330 : F) * B ^ 2) + (180 : F) * B * d ^ 2 + -((1620 : F) * B * d) + (30 : F) * B * f + -(B * g ^ 2) + (510 : F) * B + (120 : F) * d ^ 3 + -((6 : F) * d ^ 2 * f)) +
    (-((300 : F) * d ^ 2) + (18 : F) * d * f + -((36 : F) * d) + f ^ 2 + -((6 : F) * f * t) + (4 : F) * f + (10 : F))) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg0_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg0_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g in_sg0_m5p (by decide),
      evalRadixFlat_monom5 f d B t g in_sg0_m5n (by decide)]
  simp only [in_sg0_m5p, in_sg0_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

def sg0_t5Rp : BlockTree := (BlockTree.node (BlockTree.leaf 22 [(0, 0x24), (20, 0x12c), (21, 0x6), (378, 0x144), (398, 0x2a30), (400, 0x654), (418, 0x14640), (458, 0x7e90), (778, 0x25f8), (780, 0x14a), (798, 0x27060), (838, 0x5460)]) (BlockTree.leaf 1200 [(0, 0x11cc4), (40, 0xe10), (6803, 0x6)]))
def sg0_t5Rn : BlockTree := (BlockTree.leaf 2 [(0, 0xa), (1, 0x4), (2, 0x1), (21, 0x12), (60, 0x78), (400, 0x1fe), (401, 0x1e), (440, 0xb4), (458, 0x1a5e0), (838, 0x20850), (1218, 0x7e90)])
def gel_sg0_Up : BlockTree := (BlockTree.leaf 440 [(0, 0xb4), (380, 0x3c), (159961, 0x1)])
def gel_sg0_Un : BlockTree := (BlockTree.leaf 400 [(0, 0x12), (20, 0x12c), (400, 0x10e)])
def gel_sg0_Wp : BlockTree := (BlockTree.leaf 2 [(0, 0x1)])
def gel_sg0_Wn : BlockTree := (BlockTree.leaf 0 [])
def gel_sg0_Gp : BlockTree := (BlockTree.leaf 0 [])
def gel_sg0_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
lemma gel_sg0_cert : checkComb2Tree (2 ^ 40) 5 20
    [1, 2, 2, 0, 1] [1, 2, 1, 0, 1] [2, 0, 0, 0, 0] [2, 3, 2, 1, 2] [0, 0, 0, 0, 0] [4, 4, 3, 1, 0]
    gel_sg0_Up gel_sg0_Un fgpiv_t5p fgpiv_t5n
    gel_sg0_Wp gel_sg0_Wn in_sg0_t5p in_sg0_t5n
    gel_sg0_Gp gel_sg0_Gn sg0_t5Rp sg0_t5Rn = true := by
  decide +kernel

def sg0_tp : BlockTree := (BlockTree.leaf 62 [(0, 0x24), (60, 0x12c), (61, 0x6), (3538, 0x144), (3598, 0x2a30), (3600, 0x654), (3658, 0x14640), (3778, 0x7e90), (7138, 0x25f8), (7140, 0x14a), (7198, 0x27060), (7318, 0x5460), (10738, 0x11cc4), (10858, 0xe10), (215941, 0x6)])
def sg0_tn : BlockTree := (BlockTree.leaf 2 [(0, 0xa), (1, 0x4), (2, 0x1), (61, 0x12), (180, 0x78), (3600, 0x1fe), (3601, 0x1e), (3720, 0xb4), (3778, 0x1a5e0), (7318, 0x20850), (10858, 0x7e90)])
lemma sg0_rk_p : checkSameTree (2 ^ 40) (rekeyTree4 20 60 sg0_t5Rp) sg0_tp = true := by decide +kernel
lemma sg0_rk_n : checkSameTree (2 ^ 40) (rekeyTree4 20 60 sg0_t5Rn) sg0_tn = true := by decide +kernel
lemma gel_sg0_step {F : Type*} [Field F] [CharZero F]
    {B d f g t : F} (hf : f ≠ 0)
    (hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0)
    (hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5n = 0) :
    evalRadixTree 4 60 ![f, d, B, t] sg0_tp - evalRadixTree 4 60 ![f, d, B, t] sg0_tn = 0 := by
  have hc := comb2_tree_identity ![f, d, B, t, g] gel_sg0_cert
  rw [hfg5, hin5, mul_zero, mul_zero, add_zero] at hc
  have hGne : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg0_Gp -
      evalRadixTree 5 20 ![f, d, B, t, g] gel_sg0_Gn ≠ 0 := by
    have heq : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg0_Gp -
        evalRadixTree 5 20 ![f, d, B, t, g] gel_sg0_Gn = (-1 : F) * f ^ 0 := by
      simp only [gel_sg0_Gp, gel_sg0_Gn, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num; try ring
    rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)
  have hr5 := (mul_eq_zero.mp hc.symm).resolve_left hGne
  rw [evalRadixTree_drop5to4 (b₀ := 4) (b₁ := 4) (b₂ := 3) (b₃ := 1) f d B t g sg0_t5Rp (by decide),
      evalRadixTree_drop5to4 (b₀ := 4) (b₁ := 4) (b₂ := 3) (b₃ := 1) f d B t g sg0_t5Rn (by decide),
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg0_t5Rp,
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg0_t5Rn,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg0_rk_p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg0_rk_n] at hr5
  exact hr5

def in_sg1_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,214), (0,1,0,0,0,2220), (1,1,0,0,0,240), (0,3,0,0,0,120), (0,0,1,0,0,2840), (1,0,1,0,0,40), (0,0,0,0,1,4), (0,1,0,0,1,18), (0,0,1,0,1,30)]
def in_sg1_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1,0,0,0,0,200), (2,0,0,0,0,5), (0,2,0,0,0,2340), (0,1,1,0,0,1560), (0,0,2,0,0,66), (0,2,0,0,1,6), (0,0,0,1,1,6)]
def in_sg1_t5p : BlockTree := (BlockTree.leaf 0 [(0, 0xd6), (20, 0x8ac), (21, 0xf0), (60, 0x78), (400, 0xb18), (401, 0x28), (160000, 0x4), (160020, 0x12), (160400, 0x1e)])
def in_sg1_t5n : BlockTree := (BlockTree.leaf 1 [(0, 0xc8), (1, 0x5), (39, 0x924), (419, 0x618), (799, 0x42), (160039, 0x6), (167999, 0x6)])
lemma in_sg1_same5p : checkSameTree (2 ^ 32) in_sg1_t5p (BlockTree.leaf 0 (monom5ToFlat 20 in_sg1_m5p)) = true := by decide +kernel
lemma in_sg1_same5n : checkSameTree (2 ^ 32) in_sg1_t5n (BlockTree.leaf 0 (monom5ToFlat 20 in_sg1_m5n)) = true := by decide +kernel
lemma in_sg1_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5n =
    ((-((66 : F) * B ^ 2) + -((1560 : F) * B * d) + (40 : F) * B * f + (30 : F) * B * g + (2840 : F) * B + (120 : F) * d ^ 3 + -((6 : F) * d ^ 2 * g) + -((2340 : F) * d ^ 2)) +
    ((240 : F) * d * f + (18 : F) * d * g + (2220 : F) * d + -((5 : F) * f ^ 2) + -((200 : F) * f) + -((6 : F) * g * t) + (4 : F) * g + (214 : F))) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg1_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg1_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g in_sg1_m5p (by decide),
      evalRadixFlat_monom5 f d B t g in_sg1_m5n (by decide)]
  simp only [in_sg1_m5p, in_sg1_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

def sg1_t5Rp : BlockTree := (BlockTree.leaf 1 [(0, 0xd6), (20, 0x8ac), (21, 0xf0), (59, 0x13b0), (60, 0x78), (400, 0xb18), (401, 0x28), (439, 0x1fa4), (819, 0x708), (7999, 0x6c), (8019, 0x708), (8399, 0x654)])
def sg1_t5Rn : BlockTree := (BlockTree.node (BlockTree.leaf 0 [(0, 0x48), (2, 0xc8), (3, 0x5), (20, 0x5f4), (40, 0x11dc), (41, 0x924), (80, 0x438), (400, 0x654), (420, 0x3534), (421, 0x618), (460, 0x168), (800, 0x1fa4)]) (BlockTree.leaf 801 [(0, 0x42), (7239, 0x438), (7619, 0x168)]))
def gel_sg1_Up : BlockTree := (BlockTree.leaf 40 [(0, 0x6), (7960, 0x6)])
def gel_sg1_Un : BlockTree := (BlockTree.leaf 0 [(0, 0x4), (20, 0x12), (400, 0x1e)])
def gel_sg1_Wp : BlockTree := (BlockTree.leaf 1 [(0, 0x1)])
def gel_sg1_Wn : BlockTree := (BlockTree.leaf 0 [])
def gel_sg1_Gp : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def gel_sg1_Gn : BlockTree := (BlockTree.leaf 0 [])
lemma gel_sg1_cert : checkComb2Tree (2 ^ 40) 5 20
    [0, 2, 1, 1, 0] [1, 2, 1, 0, 1] [1, 0, 0, 0, 0] [2, 3, 2, 1, 1] [0, 0, 0, 0, 0] [3, 4, 2, 1, 0]
    gel_sg1_Up gel_sg1_Un fgpiv_t5p fgpiv_t5n
    gel_sg1_Wp gel_sg1_Wn in_sg1_t5p in_sg1_t5n
    gel_sg1_Gp gel_sg1_Gn sg1_t5Rp sg1_t5Rn = true := by
  decide +kernel

def sg1_tp : BlockTree := (BlockTree.leaf 1 [(0, 0xd6), (60, 0x8ac), (61, 0xf0), (179, 0x13b0), (180, 0x78), (3600, 0xb18), (3601, 0x28), (3719, 0x1fa4), (7259, 0x708), (215999, 0x6c), (216059, 0x708), (219599, 0x654)])
def sg1_tn : BlockTree := (BlockTree.leaf 0 [(0, 0x48), (2, 0xc8), (3, 0x5), (60, 0x5f4), (120, 0x11dc), (121, 0x924), (240, 0x438), (3600, 0x654), (3660, 0x3534), (3661, 0x618), (3780, 0x168), (7200, 0x1fa4), (7201, 0x42), (216120, 0x438), (219660, 0x168)])
lemma sg1_rk_p : checkSameTree (2 ^ 32) (rekeyTree4 20 60 sg1_t5Rp) sg1_tp = true := by decide +kernel
lemma sg1_rk_n : checkSameTree (2 ^ 32) (rekeyTree4 20 60 sg1_t5Rn) sg1_tn = true := by decide +kernel
lemma gel_sg1_step {F : Type*} [Field F] [CharZero F]
    {B d f g t : F} (hf : f ≠ 0)
    (hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0)
    (hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5n = 0) :
    evalRadixTree 4 60 ![f, d, B, t] sg1_tp - evalRadixTree 4 60 ![f, d, B, t] sg1_tn = 0 := by
  have hc := comb2_tree_identity ![f, d, B, t, g] gel_sg1_cert
  rw [hfg5, hin5, mul_zero, mul_zero, add_zero] at hc
  have hGne : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg1_Gp -
      evalRadixTree 5 20 ![f, d, B, t, g] gel_sg1_Gn ≠ 0 := by
    have heq : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg1_Gp -
        evalRadixTree 5 20 ![f, d, B, t, g] gel_sg1_Gn = (1 : F) * f ^ 0 := by
      simp only [gel_sg1_Gp, gel_sg1_Gn, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num; try ring
    rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)
  have hr5 := (mul_eq_zero.mp hc.symm).resolve_left hGne
  rw [evalRadixTree_drop5to4 (b₀ := 3) (b₁ := 4) (b₂ := 2) (b₃ := 1) f d B t g sg1_t5Rp (by decide),
      evalRadixTree_drop5to4 (b₀ := 3) (b₁ := 4) (b₂ := 2) (b₃ := 1) f d B t g sg1_t5Rn (by decide),
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg1_t5Rp,
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg1_t5Rn,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg1_rk_p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg1_rk_n] at hr5
  exact hr5

def in_sg2_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1,0,0,0,0,352), (2,0,0,0,0,28), (0,2,0,0,0,8640), (1,2,0,0,0,102), (0,1,1,0,0,11280), (0,0,2,0,0,1116), (0,1,0,1,0,720), (0,0,1,1,0,120), (1,0,0,0,1,12), (0,2,0,0,1,102), (0,1,1,0,1,120)]
def in_sg2_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,320), (0,1,0,0,0,3564), (1,1,0,0,0,1026), (0,3,0,0,0,1800), (0,0,1,0,0,7750), (1,0,1,0,0,350), (0,2,1,0,0,1140), (0,0,0,1,0,600), (1,0,0,1,0,18), (0,1,0,0,1,146), (1,1,0,0,1,6), (0,0,1,0,1,450), (0,0,0,1,1,18), (0,0,1,0,2,3)]
def in_sg2_t5p : BlockTree := (BlockTree.leaf 1 [(0, 0x160), (1, 0x1c), (39, 0x21c0), (40, 0x66), (419, 0x2c10), (799, 0x45c), (8019, 0x2d0), (8399, 0x78), (160000, 0xc), (160039, 0x66), (160419, 0x78)])
def in_sg2_t5n : BlockTree := (BlockTree.leaf 0 [(0, 0x140), (20, 0xdec), (21, 0x402), (60, 0x708), (400, 0x1e46), (401, 0x15e), (440, 0x474), (8000, 0x258), (8001, 0x12), (160020, 0x92), (160021, 0x6), (160400, 0x1c2), (168000, 0x12), (320400, 0x3)])
lemma in_sg2_same5p : checkSameTree (2 ^ 32) in_sg2_t5p (BlockTree.leaf 0 (monom5ToFlat 20 in_sg2_m5p)) = true := by decide +kernel
lemma in_sg2_same5n : checkSameTree (2 ^ 32) in_sg2_t5n (BlockTree.leaf 0 (monom5ToFlat 20 in_sg2_m5n)) = true := by decide +kernel
lemma in_sg2_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5n =
    ((((1116 : F) * B ^ 2 + -((1140 : F) * B * d ^ 2) + (120 : F) * B * d * g + (11280 : F) * B * d + -((350 : F) * B * f) + -((3 : F) * B * g ^ 2) + -((450 : F) * B * g) + (120 : F) * B * t) +
    (-((7750 : F) * B) + -((1800 : F) * d ^ 3) + (102 : F) * d ^ 2 * f + (102 : F) * d ^ 2 * g + (8640 : F) * d ^ 2 + -((6 : F) * d * f * g) + -((1026 : F) * d * f) + -((146 : F) * d * g))) +
    (((720 : F) * d * t + -((3564 : F) * d) + (28 : F) * f ^ 2 + (12 : F) * f * g + -((18 : F) * f * t) + (352 : F) * f + -((18 : F) * g * t) + -((600 : F) * t)) +
    (-((320 : F))))) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg2_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg2_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g in_sg2_m5p (by decide),
      evalRadixFlat_monom5 f d B t g in_sg2_m5n (by decide)]
  simp only [in_sg2_m5p, in_sg2_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

def sg2_t5Rp : BlockTree := (BlockTree.node (BlockTree.leaf 2 [(0, 0x10c), (20, 0xdc8), (21, 0x201), (59, 0x6f18), (60, 0x5a0), (398, 0x1e6), (400, 0x1577), (401, 0xaf), (418, 0x3f48), (438, 0x1e960), (439, 0x12b6a), (440, 0x2ee)]) (BlockTree.leaf 480 [(0, 0xbdd8), (320, 0x38f4), (340, 0x3a890), (341, 0x7404), (380, 0x7e90), (720, 0x1ab26), (760, 0x1518), (7522, 0x12c), (7523, 0x9), (7561, 0x654), (7941, 0x21c)]))
def sg2_t5Rn : BlockTree := (BlockTree.node (BlockTree.leaf 3 [(0, 0xb0), (1, 0xe), (18, 0x522), (38, 0x51f6), (39, 0x189c), (40, 0x33), (78, 0x23dc), (398, 0xfd2), (418, 0x15072), (419, 0x1a9a), (457, 0x278d0), (458, 0x3624)]) (BlockTree.leaf 801 [(0, 0xed4e), (1, 0x22e), (39, 0x30c78), (40, 0xe10), (419, 0xbdd8), (7200, 0xa2), (7220, 0xa8c), (7221, 0x168), (7600, 0x97e), (7601, 0x3c)]))
def gel_sg2_Up : BlockTree := (BlockTree.leaf 21 [(0, 0x92), (1, 0x6), (380, 0x1c2), (419, 0x21c), (799, 0xb4), (7980, 0x12), (160380, 0x3)])
def gel_sg2_Un : BlockTree := (BlockTree.leaf 2 [(0, 0xc), (39, 0x66), (398, 0x36), (418, 0x384), (419, 0x78), (798, 0x32a)])
def gel_sg2_Wp : BlockTree := (BlockTree.leaf 2 [(0, 0x1)])
def gel_sg2_Wn : BlockTree := (BlockTree.leaf 0 [])
def gel_sg2_Gp : BlockTree := (BlockTree.leaf 0 [])
def gel_sg2_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x2)])
lemma gel_sg2_cert : checkComb2Tree (2 ^ 40) 5 20
    [2, 2, 2, 1, 1] [1, 2, 1, 0, 1] [2, 0, 0, 0, 0] [2, 3, 2, 1, 2] [0, 0, 0, 0, 0] [4, 4, 3, 1, 0]
    gel_sg2_Up gel_sg2_Un fgpiv_t5p fgpiv_t5n
    gel_sg2_Wp gel_sg2_Wn in_sg2_t5p in_sg2_t5n
    gel_sg2_Gp gel_sg2_Gn sg2_t5Rp sg2_t5Rn = true := by
  decide +kernel

def sg2_tp : BlockTree := (BlockTree.leaf 2 [(0, 0x10c), (60, 0xdc8), (61, 0x201), (179, 0x6f18), (180, 0x5a0), (3598, 0x1e6), (3600, 0x1577), (3601, 0xaf), (3658, 0x3f48), (3718, 0x1e960), (3719, 0x12b6a), (3720, 0x2ee), (3838, 0xbdd8), (7198, 0x38f4), (7258, 0x3a890), (7259, 0x7404), (7378, 0x7e90), (10798, 0x1ab26), (10918, 0x1518), (216000, 0x12c), (216001, 0x9), (216119, 0x654), (219659, 0x21c)])
def sg2_tn : BlockTree := (BlockTree.leaf 3 [(0, 0xb0), (1, 0xe), (58, 0x522), (118, 0x51f6), (119, 0x189c), (120, 0x33), (238, 0x23dc), (3598, 0xfd2), (3658, 0x15072), (3659, 0x1a9a), (3777, 0x278d0), (3778, 0x3624), (7198, 0xed4e), (7199, 0x22e), (7317, 0x30c78), (7318, 0xe10), (10857, 0xbdd8), (215998, 0xa2), (216058, 0xa8c), (216059, 0x168), (219598, 0x97e), (219599, 0x3c)])
lemma sg2_rk_p : checkSameTree (2 ^ 40) (rekeyTree4 20 60 sg2_t5Rp) sg2_tp = true := by decide +kernel
lemma sg2_rk_n : checkSameTree (2 ^ 40) (rekeyTree4 20 60 sg2_t5Rn) sg2_tn = true := by decide +kernel
lemma gel_sg2_step {F : Type*} [Field F] [CharZero F]
    {B d f g t : F} (hf : f ≠ 0)
    (hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0)
    (hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5n = 0) :
    evalRadixTree 4 60 ![f, d, B, t] sg2_tp - evalRadixTree 4 60 ![f, d, B, t] sg2_tn = 0 := by
  have hc := comb2_tree_identity ![f, d, B, t, g] gel_sg2_cert
  rw [hfg5, hin5, mul_zero, mul_zero, add_zero] at hc
  have hGne : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg2_Gp -
      evalRadixTree 5 20 ![f, d, B, t, g] gel_sg2_Gn ≠ 0 := by
    have heq : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg2_Gp -
        evalRadixTree 5 20 ![f, d, B, t, g] gel_sg2_Gn = (-2 : F) * f ^ 0 := by
      simp only [gel_sg2_Gp, gel_sg2_Gn, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num; try ring
    rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)
  have hr5 := (mul_eq_zero.mp hc.symm).resolve_left hGne
  rw [evalRadixTree_drop5to4 (b₀ := 4) (b₁ := 4) (b₂ := 3) (b₃ := 1) f d B t g sg2_t5Rp (by decide),
      evalRadixTree_drop5to4 (b₀ := 4) (b₁ := 4) (b₂ := 3) (b₃ := 1) f d B t g sg2_t5Rn (by decide),
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg2_t5Rp,
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg2_t5Rn,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg2_rk_p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg2_rk_n] at hr5
  exact hr5

def in_sg5_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,1,0,0,0,28092), (1,1,0,0,0,208296), (2,1,0,0,0,25416), (3,1,0,0,0,150), (0,3,0,0,0,1169208), (1,3,0,0,0,119664), (0,5,0,0,0,16848), (1,0,1,0,0,778086), (2,0,1,0,0,22500), (0,2,1,0,0,11239560), (1,2,1,0,0,260820), (1,3,1,0,0,1080), (0,4,1,0,0,35640), (2,0,2,0,0,180), (0,1,2,0,0,7602876), (1,1,2,0,0,29268), (0,0,3,0,0,664632), (0,0,4,0,0,324), (1,0,0,1,0,33912), (0,1,0,1,0,11664), (0,2,0,1,0,68040), (0,1,1,1,0,210600), (0,2,1,1,0,9720), (0,0,2,1,0,32076), (0,1,2,1,0,3240), (0,0,0,2,0,16200), (1,0,0,2,0,1296), (1,0,0,0,1,48), (1,1,0,0,1,5742), (2,1,0,0,1,234), (0,3,0,0,1,8064), (1,3,0,0,1,36), (0,0,1,0,1,137988), (1,0,1,0,1,31986), (2,0,1,0,1,369), (0,2,1,0,1,287280), (0,1,2,0,1,110160), (0,2,2,0,1,1620), (0,0,3,0,1,5022), (1,0,0,1,1,702), (0,1,0,1,1,3024), (1,1,0,1,1,540), (0,0,1,1,1,16200), (0,0,0,2,1,1296), (0,0,1,0,2,11052), (1,0,1,0,2,288), (0,0,1,1,2,432), (0,0,1,0,3,183), (0,1,1,0,3,30)]
def in_sg5_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,27852), (1,0,0,0,0,4626), (2,0,0,0,0,17028), (3,0,0,0,0,309), (0,2,0,0,0,264492), (1,2,0,0,0,367524), (2,2,0,0,0,6912), (0,4,0,0,0,545400), (1,4,0,0,0,864), (0,0,1,0,0,483780), (3,0,1,0,0,15), (0,1,1,0,0,5675400), (1,1,1,0,0,1313820), (2,1,1,0,0,4320), (0,3,1,0,0,3062880), (0,0,2,0,0,5662908), (1,0,2,0,0,236178), (0,2,2,0,0,1199772), (0,3,2,0,0,16200), (1,0,3,0,0,594), (0,1,3,0,0,40824), (0,0,0,1,0,18900), (2,0,0,1,0,432), (1,1,0,1,0,14256), (1,2,0,1,0,3888), (0,3,0,1,0,6480), (0,0,1,1,0,122472), (0,1,0,2,0,19440), (0,0,1,2,0,3240), (0,0,0,0,1,442), (2,0,0,0,1,489), (3,0,0,0,1,8), (0,1,0,0,1,2520), (0,2,0,0,1,4644), (1,2,0,0,1,2970), (0,4,0,0,1,864), (0,1,1,0,1,466884), (1,1,1,0,1,22518), (1,2,1,0,1,54), (0,0,2,0,1,197640), (1,0,2,0,1,2970), (0,0,0,1,1,1080), (0,2,0,1,1,3888), (1,0,1,1,1,54), (0,1,1,1,1,6480), (0,1,1,0,2,8856), (0,2,1,0,2,648), (0,0,2,0,2,1080), (0,0,2,0,3,3)]
def in_sg5_t5p : BlockTree := (BlockTree.node (BlockTree.leaf 20 [(0, 0x6dbc), (1, 0x32da8), (2, 0x6348), (3, 0x96), (40, 0x11d738), (41, 0x1d370), (80, 0x41d0), (381, 0xbdf66), (382, 0x57e4), (420, 0xab8088), (421, 0x3fad4), (441, 0x438), (460, 0x8b38), (782, 0xb4), (800, 0x7402bc), (801, 0x7254), (1180, 0xa2438), (1580, 0x144), (7981, 0x8478), (8000, 0x2d90), (8020, 0x109c8), (8400, 0x336a8), (8420, 0x25f8), (8780, 0x7d4c)]) (BlockTree.node (BlockTree.leaf 8820 [(0, 0xca8), (7180, 0x3f48), (7181, 0x510), (151181, 0x30), (151201, 0x166e), (151202, 0xea), (151240, 0x1f80), (151241, 0x24), (151580, 0x21b04), (151581, 0x7cf2), (151582, 0x171), (151620, 0x46230), (152000, 0x1ae50), (152020, 0x654), (152380, 0x139e), (159181, 0x2be), (159200, 0xbd0), (159201, 0x21c), (159580, 0x3f48), (167180, 0x510), (311580, 0x2b2c), (311581, 0x120), (319580, 0x1b0), (471580, 0xb7)]) (BlockTree.leaf 480420 [(0, 0x1e)])))
def in_sg5_t5n : BlockTree := (BlockTree.node (BlockTree.leaf 0 [(0, 0x6ccc), (1, 0x1212), (2, 0x4284), (3, 0x135), (40, 0x4092c), (41, 0x59ba4), (42, 0x1b00), (80, 0x85278), (81, 0x360), (400, 0x761c4), (403, 0xf), (420, 0x569988), (421, 0x140c1c), (422, 0x10e0), (460, 0x2ebc60), (800, 0x5668bc), (801, 0x39a92), (840, 0x124e9c), (860, 0x3f48), (1201, 0x252), (1220, 0x9f78), (8000, 0x49d4), (8002, 0x1b0), (8021, 0x37b0)]) (BlockTree.node (BlockTree.leaf 8041 [(0, 0xf30), (19, 0x1950), (359, 0x1de68), (7979, 0x4bf0), (8359, 0xca8), (151959, 0x1ba), (151961, 0x1e9), (151962, 0x8), (151979, 0x9d8), (151999, 0x1224), (152000, 0xb9a), (152039, 0x360), (152379, 0x71fc4), (152380, 0x57f6), (152400, 0x36), (152759, 0x30408), (152760, 0xb9a), (159959, 0x438), (159999, 0xf30), (160360, 0x36), (160379, 0x1950), (312379, 0x2298), (312399, 0x288), (312759, 0x438)]) (BlockTree.leaf 480800 [(0, 0x3)])))
lemma in_sg5_same5p : checkSameTree (2 ^ 48) in_sg5_t5p (BlockTree.leaf 0 (monom5ToFlat 20 in_sg5_m5p)) = true := by decide +kernel
lemma in_sg5_same5n : checkSameTree (2 ^ 48) in_sg5_t5n (BlockTree.leaf 0 (monom5ToFlat 20 in_sg5_m5n)) = true := by decide +kernel
lemma in_sg5_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5n =
    (((((324 : F) * B ^ 4 + -((40824 : F) * B ^ 3 * d) + -((594 : F) * B ^ 3 * f) + (5022 : F) * B ^ 3 * g + (664632 : F) * B ^ 3 + -((16200 : F) * B ^ 2 * d ^ 3) + (1620 : F) * B ^ 2 * d ^ 2 * g + -((1199772 : F) * B ^ 2 * d ^ 2)) +
    (((29268 : F) * B ^ 2 * d * f + (110160 : F) * B ^ 2 * d * g + (3240 : F) * B ^ 2 * d * t + (7602876 : F) * B ^ 2 * d + (180 : F) * B ^ 2 * f ^ 2 + -((2970 : F) * B ^ 2 * f * g) + -((236178 : F) * B ^ 2 * f) + -((3 : F) * B ^ 2 * g ^ 3)) +
    (-((1080 : F) * B ^ 2 * g ^ 2) + -((197640 : F) * B ^ 2 * g) + (32076 : F) * B ^ 2 * t + -((5662908 : F) * B ^ 2) + (35640 : F) * B * d ^ 4 + (1080 : F) * B * d ^ 3 * f + -((3062880 : F) * B * d ^ 3) + -((54 : F) * B * d ^ 2 * f * g)))) +
    (((260820 : F) * B * d ^ 2 * f + -((648 : F) * B * d ^ 2 * g ^ 2) + (287280 : F) * B * d ^ 2 * g + (9720 : F) * B * d ^ 2 * t + (11239560 : F) * B * d ^ 2 + -((4320 : F) * B * d * f ^ 2) + -((22518 : F) * B * d * f * g) + -((1313820 : F) * B * d * f)) +
    (((30 : F) * B * d * g ^ 3 + -((8856 : F) * B * d * g ^ 2) + -((6480 : F) * B * d * g * t) + -((466884 : F) * B * d * g) + (210600 : F) * B * d * t + -((5675400 : F) * B * d) + -((15 : F) * B * f ^ 3) + (369 : F) * B * f ^ 2 * g) +
    ((22500 : F) * B * f ^ 2 + (288 : F) * B * f * g ^ 2 + -((54 : F) * B * f * g * t) + (31986 : F) * B * f * g + (778086 : F) * B * f + (183 : F) * B * g ^ 3 + (432 : F) * B * g ^ 2 * t + (11052 : F) * B * g ^ 2)))) +
    ((((16200 : F) * B * g * t + (137988 : F) * B * g + -((3240 : F) * B * t ^ 2) + -((122472 : F) * B * t) + -((483780 : F) * B) + (16848 : F) * d ^ 5 + -((864 : F) * d ^ 4 * f) + -((864 : F) * d ^ 4 * g)) +
    ((-((545400 : F) * d ^ 4) + (36 : F) * d ^ 3 * f * g + (119664 : F) * d ^ 3 * f + (8064 : F) * d ^ 3 * g + -((6480 : F) * d ^ 3 * t) + (1169208 : F) * d ^ 3 + -((6912 : F) * d ^ 2 * f ^ 2) + -((2970 : F) * d ^ 2 * f * g)) +
    (-((3888 : F) * d ^ 2 * f * t) + -((367524 : F) * d ^ 2 * f) + -((3888 : F) * d ^ 2 * g * t) + -((4644 : F) * d ^ 2 * g) + (68040 : F) * d ^ 2 * t + -((264492 : F) * d ^ 2) + (150 : F) * d * f ^ 3 + (234 : F) * d * f ^ 2 * g))) +
    ((((25416 : F) * d * f ^ 2 + (540 : F) * d * f * g * t + (5742 : F) * d * f * g + -((14256 : F) * d * f * t) + (208296 : F) * d * f + (3024 : F) * d * g * t + -((2520 : F) * d * g) + -((19440 : F) * d * t ^ 2)) +
    ((11664 : F) * d * t + (28092 : F) * d + -((8 : F) * f ^ 3 * g) + -((309 : F) * f ^ 3) + -((489 : F) * f ^ 2 * g) + -((432 : F) * f ^ 2 * t) + -((17028 : F) * f ^ 2) + (702 : F) * f * g * t)) +
    (((48 : F) * f * g + (1296 : F) * f * t ^ 2 + (33912 : F) * f * t + -((4626 : F) * f) + (1296 : F) * g * t ^ 2 + -((1080 : F) * g * t) + -((442 : F) * g) + (16200 : F) * t ^ 2) +
    (-((18900 : F) * t) + -((27852 : F))))))) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg5_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg5_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g in_sg5_m5p (by decide),
      evalRadixFlat_monom5 f d B t g in_sg5_m5n (by decide)]
  simp only [in_sg5_m5p, in_sg5_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

def sg5_t5Rp : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 3 [(0, 0x2564), (2, 0x15fc), (3, 0x67), (20, 0x74c0), (40, 0x9ca80), (41, 0x2ac90), (42, 0xae0), (79, 0x107a30), (80, 0x58c50), (81, 0x120), (119, 0xca80), (397, 0x56da8)]) (BlockTree.node (BlockTree.leaf 402 [(0, 0xb8d34), (1, 0x57478), (4, 0x5), (18, 0x1104ea0), (20, 0x94a990), (21, 0x537b88), (22, 0x7b750), (23, 0x640), (38, 0x113543d0), (58, 0x4fc1c2e0), (59, 0x268cb600), (60, 0x40c7e80)]) (BlockTree.leaf 463 [(0, 0x251160), (37, 0x4e18eb80), (38, 0x44f7780), (39, 0x4380), (58, 0x6ac980), (337, 0xf42fc0), (339, 0x9d2a38), (340, 0x48750c), (341, 0x1b540), (357, 0x1fbbd450), (377, 0xf3cdcd70), (378, 0x3b4a4580)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 842 [(0, 0x4394d48), (1, 0xf9e88), (21, 0x1950), (38, 0x6bca9480), (39, 0x2c7ea00), (58, 0x44988c0), (59, 0x473100), (358, 0xe4c20d0), (362, 0xc6), (378, 0xea047550), (379, 0x175f0b60), (380, 0x10ab878)]) (BlockTree.leaf 1223 [(0, 0x11d30), (37, 0x28c670a0), (38, 0xae0600), (57, 0x2918820), (58, 0xbdd80), (377, 0x47549880), (378, 0x19073a0), (379, 0x6e58c), (417, 0x6da9250), (418, 0x13c680), (797, 0xc839d0), (837, 0x34bc0)])) (BlockTree.node (BlockTree.leaf 8003 [(0, 0x2910), (2, 0x90), (20, 0x10fb0), (21, 0x1290), (39, 0x53f40), (41, 0x510), (79, 0x38f40), (400, 0x19500), (419, 0x1c9bc0), (458, 0xed4e00), (459, 0x71e80), (799, 0x163f50)]) (BlockTree.leaf 8841 [(0, 0x124ad00), (1, 0x1fa40), (380, 0x473100), (7161, 0x1e60), (7181, 0x1fa40), (7182, 0x1950), (7561, 0x1c7a0), (7562, 0x438)]))))
def sg5_t5Rn : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 2 [(0, 0xa5c), (2, 0x570), (20, 0xe7b8), (22, 0x1c8c0), (23, 0x2438), (24, 0x32), (40, 0x3dda0), (60, 0x40a70), (61, 0xfbb80), (62, 0xd2a8), (100, 0x8b380), (101, 0x1e60)]) (BlockTree.node (BlockTree.leaf 401 [(0, 0x123690), (3, 0x49866), (4, 0x201c), (20, 0x25082a0), (40, 0x106f6620), (41, 0x3ac6428), (42, 0x7ea5a8), (43, 0x1bc60), (63, 0x168), (79, 0x9db9b8e0), (80, 0x190ac940), (81, 0x13a1f00)]) (BlockTree.leaf 483 [(0, 0x2490), (37, 0x3d2e1c0), (57, 0x379e480), (318, 0x2209d40), (322, 0x3c), (338, 0x2127fe40), (339, 0x4b8e878), (340, 0x53e320), (341, 0x42f0), (377, 0x14ed31cc0), (378, 0x1c708200), (379, 0xd9b1b0)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 882 [(0, 0x17bb0), (38, 0x320e740), (319, 0xfcc8fd0), (320, 0x179be9c), (321, 0x7758c), (358, 0xd64c64f0), (359, 0x86935e0), (360, 0x2943c0), (380, 0x7e90), (418, 0xcfa440), (721, 0x6c), (738, 0x27c8d210)]) (BlockTree.leaf 1621 [(0, 0xb1fa80), (1, 0x18858), (39, 0x488280), (59, 0x34bc0), (379, 0x12c56b8), (419, 0x2c7ea0), (6381, 0x1950), (6383, 0x2c28), (6401, 0x15f00), (6422, 0x2a30), (6441, 0x8b380), (6442, 0x7620)])) (BlockTree.node (BlockTree.leaf 8401 [(0, 0xb640), (20, 0x17bb00), (22, 0xa050), (40, 0xb78400), (41, 0x1efb40), (42, 0x2a30), (80, 0x473100), (400, 0x155b80), (402, 0x3cc0), (420, 0x15f3600), (421, 0xdd7c0), (460, 0x2f7600)]) (BlockTree.leaf 9201 [(0, 0xa02e40), (40, 0x7e900), (6802, 0x1518), (6803, 0x1b0), (6841, 0x12fc0), (7221, 0x6540)]))))
def gel_sg5_Up : BlockTree := (BlockTree.leaf 2 [(0, 0x1ba), (2, 0x1e9), (3, 0x8), (20, 0x9d8), (40, 0x1224), (41, 0xb9a), (80, 0x360), (399, 0x30918), (419, 0x3028e0), (420, 0x87144), (421, 0x57f6), (441, 0x36), (458, 0x10757a0), (459, 0x155b80), (479, 0x1c7a0), (799, 0x2d3c78), (800, 0x433c8), (801, 0xb9a), (838, 0x12e98b0), (839, 0x86790), (859, 0x97e0), (1218, 0x406b18), (1219, 0xfd20), (1598, 0x3564c), (1638, 0x2a30), (8000, 0x438), (8040, 0xf30), (8399, 0x1e60), (8401, 0x36), (8419, 0x1fa40), (8420, 0x1950), (8799, 0x1c7a0), (160399, 0xcde), (160419, 0xd890), (160420, 0x2298), (160440, 0x288), (160799, 0xc0cc), (160800, 0x438), (161219, 0xb4), (320800, 0x3)])
def gel_sg5_Un : BlockTree := (BlockTree.leaf 3 [(0, 0x30), (20, 0x166e), (21, 0xea), (59, 0x1f80), (60, 0x24), (397, 0xe79c), (399, 0x206c4), (400, 0x7cf2), (401, 0x171), (417, 0x1e4e48), (437, 0xee2960), (438, 0x4712a0), (439, 0x52cb0), (477, 0x2908b0), (497, 0xed4e0), (797, 0x1b207c), (817, 0x1c24920), (818, 0x338c40), (819, 0x1f1d0), (839, 0x654), (857, 0x448e0), (877, 0x86790), (1197, 0xcb1e34), (1198, 0x47310), (1199, 0x139e), (1237, 0x15180), (1257, 0xa8c0), (1617, 0x17bb0), (8000, 0x2be), (8019, 0xbd0), (8020, 0x21c), (8399, 0x3f48), (8438, 0x12fc0), (8818, 0x6540), (15999, 0x510), (160399, 0x2b2c), (160400, 0x120), (160438, 0x5d84), (160458, 0x1518), (160818, 0xec4), (160838, 0x4ec), (161198, 0x32a), (168399, 0x1b0), (320399, 0xb7), (320419, 0x1e)])
def gel_sg5_Wp : BlockTree := (BlockTree.leaf 3 [(0, 0x1)])
def gel_sg5_Wn : BlockTree := (BlockTree.leaf 0 [])
def gel_sg5_Gp : BlockTree := (BlockTree.leaf 0 [])
def gel_sg5_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x3)])
lemma gel_sg5_cert : checkComb2Tree (2 ^ 56) 5 20
    [5, 5, 4, 2, 2] [1, 2, 1, 0, 1] [3, 0, 0, 0, 0] [3, 5, 4, 2, 3] [0, 0, 0, 0, 0] [6, 7, 5, 2, 0]
    gel_sg5_Up gel_sg5_Un fgpiv_t5p fgpiv_t5n
    gel_sg5_Wp gel_sg5_Wn in_sg5_t5p in_sg5_t5n
    gel_sg5_Gp gel_sg5_Gn sg5_t5Rp sg5_t5Rn = true := by
  decide +kernel

def sg5_tp : BlockTree := (BlockTree.node (BlockTree.leaf 3 [(0, 0x2564), (2, 0x15fc), (3, 0x67), (60, 0x74c0), (120, 0x9ca80), (121, 0x2ac90), (122, 0xae0), (239, 0x107a30), (240, 0x58c50), (241, 0x120), (359, 0xca80), (3597, 0x56da8), (3599, 0xb8d34), (3600, 0x57478), (3603, 0x5), (3657, 0x1104ea0), (3659, 0x94a990), (3660, 0x537b88), (3661, 0x7b750), (3662, 0x640), (3717, 0x113543d0), (3777, 0x4fc1c2e0), (3778, 0x268cb600), (3779, 0x40c7e80), (3780, 0x251160), (3897, 0x4e18eb80), (3898, 0x44f7780), (3899, 0x4380), (3958, 0x6ac980), (7197, 0xf42fc0), (7199, 0x9d2a38), (7200, 0x48750c), (7201, 0x1b540), (7257, 0x1fbbd450), (7317, 0xf3cdcd70), (7318, 0x3b4a4580), (7319, 0x4394d48), (7320, 0xf9e88), (7380, 0x1950), (7437, 0x6bca9480), (7438, 0x2c7ea00), (7497, 0x44988c0), (7498, 0x473100), (10797, 0xe4c20d0), (10801, 0xc6), (10857, 0xea047550), (10858, 0x175f0b60), (10859, 0x10ab878)]) (BlockTree.leaf 10863 [(0, 0x11d30), (117, 0x28c670a0), (118, 0xae0600), (177, 0x2918820), (178, 0xbdd80), (3537, 0x47549880), (3538, 0x19073a0), (3539, 0x6e58c), (3657, 0x6da9250), (3658, 0x13c680), (7197, 0xc839d0), (7317, 0x34bc0), (205140, 0x2910), (205142, 0x90), (205200, 0x10fb0), (205201, 0x1290), (205259, 0x53f40), (205261, 0x510), (205379, 0x38f40), (208740, 0x19500), (208799, 0x1c9bc0), (208918, 0xed4e00), (208919, 0x71e80), (212339, 0x163f50), (212458, 0x124ad00), (212459, 0x1fa40), (215998, 0x473100), (421139, 0x1e60), (421199, 0x1fa40), (421200, 0x1950), (424739, 0x1c7a0), (424740, 0x438)]))
def sg5_tn : BlockTree := (BlockTree.node (BlockTree.leaf 2 [(0, 0xa5c), (2, 0x570), (60, 0xe7b8), (62, 0x1c8c0), (63, 0x2438), (64, 0x32), (120, 0x3dda0), (180, 0x40a70), (181, 0xfbb80), (182, 0xd2a8), (300, 0x8b380), (301, 0x1e60), (3599, 0x123690), (3602, 0x49866), (3603, 0x201c), (3659, 0x25082a0), (3719, 0x106f6620), (3720, 0x3ac6428), (3721, 0x7ea5a8), (3722, 0x1bc60), (3782, 0x168), (3838, 0x9db9b8e0), (3839, 0x190ac940), (3840, 0x13a1f00), (3841, 0x2490), (3958, 0x3d2e1c0), (4018, 0x379e480), (7199, 0x2209d40), (7203, 0x3c), (7259, 0x2127fe40), (7260, 0x4b8e878), (7261, 0x53e320), (7262, 0x42f0), (7378, 0x14ed31cc0), (7379, 0x1c708200), (7380, 0xd9b1b0), (7440, 0x17bb0), (7558, 0x320e740), (10799, 0xfcc8fd0), (10800, 0x179be9c), (10801, 0x7758c), (10918, 0xd64c64f0), (10919, 0x86935e0), (10920, 0x2943c0), (10980, 0x7e90), (11098, 0xcfa440), (14401, 0x6c), (14458, 0x27c8d210)]) (BlockTree.leaf 14461 [(0, 0xb1fa80), (1, 0x18858), (119, 0x488280), (179, 0x34bc0), (3539, 0x12c56b8), (3659, 0x2c7ea0), (201541, 0x1950), (201543, 0x2c28), (201601, 0x15f00), (201662, 0x2a30), (201721, 0x8b380), (201722, 0x7620), (205140, 0xb640), (205200, 0x17bb00), (205202, 0xa050), (205260, 0xb78400), (205261, 0x1efb40), (205262, 0x2a30), (205380, 0x473100), (208740, 0x155b80), (208742, 0x3cc0), (208800, 0x15f3600), (208801, 0xdd7c0), (208920, 0x2f7600), (212340, 0xa02e40), (212460, 0x7e900), (417542, 0x1518), (417543, 0x1b0), (417661, 0x12fc0), (421201, 0x6540)]))
lemma sg5_rk_p : checkSameTree (2 ^ 56) (rekeyTree4 20 60 sg5_t5Rp) sg5_tp = true := by decide +kernel
lemma sg5_rk_n : checkSameTree (2 ^ 56) (rekeyTree4 20 60 sg5_t5Rn) sg5_tn = true := by decide +kernel
lemma gel_sg5_step {F : Type*} [Field F] [CharZero F]
    {B d f g t : F} (hf : f ≠ 0)
    (hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0)
    (hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5n = 0) :
    evalRadixTree 4 60 ![f, d, B, t] sg5_tp - evalRadixTree 4 60 ![f, d, B, t] sg5_tn = 0 := by
  have hc := comb2_tree_identity ![f, d, B, t, g] gel_sg5_cert
  rw [hfg5, hin5, mul_zero, mul_zero, add_zero] at hc
  have hGne : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg5_Gp -
      evalRadixTree 5 20 ![f, d, B, t, g] gel_sg5_Gn ≠ 0 := by
    have heq : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg5_Gp -
        evalRadixTree 5 20 ![f, d, B, t, g] gel_sg5_Gn = (-3 : F) * f ^ 0 := by
      simp only [gel_sg5_Gp, gel_sg5_Gn, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num; try ring
    rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)
  have hr5 := (mul_eq_zero.mp hc.symm).resolve_left hGne
  rw [evalRadixTree_drop5to4 (b₀ := 6) (b₁ := 7) (b₂ := 5) (b₃ := 2) f d B t g sg5_t5Rp (by decide),
      evalRadixTree_drop5to4 (b₀ := 6) (b₁ := 7) (b₂ := 5) (b₃ := 2) f d B t g sg5_t5Rn (by decide),
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg5_t5Rp,
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg5_t5Rn,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg5_rk_p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg5_rk_n] at hr5
  exact hr5

def in_sg76_m5p : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(5,0,0,0,0,200), (1,1,0,0,0,5518860), (2,1,0,0,0,1779120), (3,1,0,0,0,803160), (1,2,0,0,0,5762700), (4,2,0,0,0,450), (1,3,0,0,0,451440), (2,3,0,0,0,2187000), (3,3,0,0,0,5400), (1,4,0,0,0,3607200), (1,6,0,0,0,498960), (2,0,1,0,0,11394000), (3,0,1,0,0,1249200), (1,1,1,0,0,73769940), (1,2,1,0,0,163162620), (2,2,1,0,0,10800000), (1,4,1,0,0,7079400), (1,5,1,0,0,486000), (3,0,2,0,0,36360), (1,1,2,0,0,262610640), (2,1,2,0,0,1298700), (2,2,2,0,0,17820), (1,3,2,0,0,1866240), (1,0,3,0,0,25674300), (1,0,4,0,0,174960), (1,0,0,1,0,393660), (2,0,0,1,0,952560), (3,0,0,1,0,38880), (1,2,0,1,0,10180080), (2,2,0,1,0,842400), (1,1,1,1,0,38264400), (2,1,1,1,0,388800), (1,0,2,1,0,5725080), (1,1,0,2,0,408240), (1,2,0,2,0,58320), (1,0,1,2,0,32400), (2,1,0,0,1,90270), (3,1,0,0,1,10320), (0,2,0,0,1,1293060), (0,3,0,0,1,2103840), (1,3,0,0,1,725040), (2,3,0,0,1,51480), (2,4,0,0,1,1620), (0,5,0,0,1,3557520), (2,0,1,0,1,371790), (3,0,1,0,1,13995), (1,1,1,0,1,7079040), (2,2,1,0,1,109080), (0,3,1,0,1,58514400), (0,0,2,0,1,13103964), (2,1,2,0,1,5400), (0,2,2,0,1,128665260), (0,1,3,0,1,34003800), (0,0,4,0,1,1644300), (0,1,4,0,1,9720), (0,0,0,1,1,3156), (1,0,0,1,1,10800), (2,0,0,1,1,28710), (3,0,0,1,1,480), (0,2,0,1,1,265680), (1,2,0,1,1,38880), (2,2,0,1,1,1620), (0,4,0,1,1,71280), (0,0,1,1,1,5000400), (1,1,1,1,1,64800), (0,2,1,1,1,9169200), (0,3,1,1,1,64800), (0,1,2,1,1,3402000), (0,2,2,1,1,97200), (0,0,3,1,1,239760), (0,1,0,2,1,45360), (0,0,1,2,1,243000), (0,0,0,3,1,12960), (0,2,0,0,2,27000), (2,2,0,0,2,270), (0,3,0,0,2,122040), (1,3,0,0,2,7560), (0,5,0,0,2,32400), (0,1,1,0,2,1412280), (1,1,1,0,2,345150), (2,1,1,0,2,270), (0,3,1,0,2,1898640), (0,4,1,0,2,7560), (0,0,2,0,2,5849820), (1,0,2,0,2,217350), (0,2,2,0,2,3013200), (0,3,2,0,2,48600), (0,1,3,0,2,390420), (1,0,0,1,2,162), (1,1,0,1,2,2700), (0,0,1,1,2,663120), (1,0,1,1,2,11610), (0,0,1,2,2,12960), (0,1,1,0,3,46800), (1,1,1,0,3,1890), (1,2,1,0,3,90), (0,3,1,0,3,1800), (0,0,2,0,3,247500), (1,0,2,0,3,2010), (0,0,1,1,3,15120), (0,1,1,1,3,4320), (0,0,1,0,4,9), (0,1,1,0,4,150), (0,0,2,0,4,2805)]
def in_sg76_m5n : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1,0,0,0,0,1117900), (2,0,0,0,0,377090), (3,0,0,0,0,233520), (4,0,0,0,0,17645), (4,1,0,0,0,1950), (2,2,0,0,0,6986520), (3,2,0,0,0,185220), (2,4,0,0,0,59400), (1,5,0,0,0,2585520), (2,5,0,0,0,32400), (1,0,1,0,0,71139480), (4,0,1,0,0,4350), (2,1,1,0,0,41169600), (3,1,1,0,0,132300), (3,2,1,0,0,5400), (1,3,1,0,0,72084600), (2,3,1,0,0,572400), (1,0,2,0,0,147396060), (2,0,2,0,0,12382830), (1,2,2,0,0,53981640), (2,0,3,0,0,133380), (1,1,3,0,0,732240), (1,2,3,0,0,9720), (1,1,0,1,0,3306960), (2,1,0,1,0,2030400), (3,1,0,1,0,21600), (1,3,0,1,0,4950720), (1,4,0,1,0,71280), (1,0,1,1,0,20698740), (2,0,1,1,0,1458000), (1,2,1,1,0,8699400), (1,3,1,1,0,97200), (1,1,2,1,0,1017360), (1,0,0,2,0,670680), (1,0,0,3,0,12960), (0,0,0,0,1,18260), (1,0,0,0,1,39680), (2,0,0,0,1,9900), (3,0,0,0,1,9880), (4,0,0,0,1,40), (0,1,0,0,1,6540), (1,1,0,0,1,4680), (1,2,0,0,1,51840), (2,2,0,0,1,136170), (3,2,0,0,1,2640), (0,4,0,0,1,6639840), (1,4,0,0,1,401760), (0,6,0,0,1,498960), (0,0,1,0,1,3312180), (1,0,1,0,1,3667140), (0,1,1,0,1,5067000), (2,1,1,0,1,630540), (3,1,1,0,1,450), (0,2,1,0,1,34947720), (1,2,1,0,1,2286900), (1,3,1,0,1,302400), (0,4,1,0,1,12830400), (1,4,1,0,1,16200), (0,5,1,0,1,401760), (1,0,2,0,1,253368), (2,0,2,0,1,97200), (0,1,2,0,1,157788324), (1,1,2,0,1,961200), (1,2,2,0,1,171720), (0,3,2,0,1,15532560), (0,4,2,0,1,486000), (0,0,3,0,1,47318472), (1,0,3,0,1,385830), (1,1,3,0,1,17820), (0,2,3,0,1,1558440), (0,1,0,1,1,43200), (1,1,0,1,1,30240), (2,1,0,1,1,25380), (0,3,0,1,1,82080), (1,0,1,1,1,162000), (2,0,1,1,1,17820), (0,1,1,1,1,14132880), (0,0,2,1,1,4544100), (0,0,0,2,1,16200), (1,0,0,2,1,12960), (0,2,0,2,1,58320), (0,1,1,2,1,97200), (0,0,0,0,2,270), (1,0,0,0,2,108), (2,0,0,0,2,27), (0,1,0,0,2,3528), (1,1,0,0,2,2286), (2,1,0,0,2,450), (1,2,0,0,2,6858), (0,4,0,0,2,135000), (1,4,0,0,2,1620), (0,0,1,0,2,255600), (1,0,1,0,2,161910), (2,0,1,0,2,4095), (0,2,1,0,2,3446820), (1,2,1,0,2,126630), (1,3,1,0,2,1620), (0,1,2,0,2,11094300), (1,1,2,0,2,56700), (0,0,3,0,2,1828170), (1,2,0,1,2,1620), (0,1,1,1,2,531360), (1,1,1,1,2,1620), (0,2,1,1,2,38880), (0,0,2,1,2,64800), (0,0,1,0,3,4260), (1,0,1,0,3,3185), (2,0,1,0,3,40), (0,2,1,0,3,40500), (0,1,2,0,3,153900), (0,0,3,0,3,16200), (0,2,1,0,4,90), (0,1,2,0,4,90)]
def in_sg76_t5p : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 5 [(0, 0xc8), (16, 0x54360c), (17, 0x1b25b0), (18, 0xc4158), (36, 0x57ee8c), (39, 0x1c2), (56, 0x6e370), (57, 0x215ef8), (58, 0x1518), (76, 0x370aa0), (116, 0x79d10), (397, 0xaddbd0), (398, 0x130fb0), (416, 0x465a3d4), (436, 0x9b9a9fc), (437, 0xa4cb80), (476, 0x6c05e8), (496, 0x76a70), (798, 0x8e08), (816, 0xfa71ed0), (817, 0x13d10c), (837, 0x459c), (856, 0x1c7a00), (1196, 0x187c23c)]) (BlockTree.leaf 1601 [(0, 0x2ab70), (6400, 0x601bc), (6401, 0xe88f0), (6402, 0x97e0), (6440, 0x9b55f0), (6441, 0xcdaa0), (6820, 0x247de50), (6821, 0x5eec0), (7200, 0x575b98), (14420, 0x63ab0), (14440, 0xe3d0), (14800, 0x7e90), (158421, 0x1609e), (158422, 0x2850), (158439, 0x13bb04), (158459, 0x201a20), (158460, 0xb1030), (158461, 0xc918), (158481, 0x654), (158499, 0x364890), (158801, 0x5ac4e), (158802, 0x36ab), (158820, 0x6c0480), (158841, 0x1aa18)])) (BlockTree.node (BlockTree.leaf 160460 [(0, 0x37cdbe0), (340, 0xc7f35c), (362, 0x1518), (380, 0x7ab46ac), (760, 0x206db58), (1140, 0x19170c), (1160, 0x25f8), (7540, 0xc54), (7541, 0x2a30), (7542, 0x7026), (7543, 0x1e0), (7580, 0x40dd0), (7581, 0x97e0), (7582, 0x654), (7620, 0x11670), (7940, 0x4c4cd0), (7961, 0xfd20), (7980, 0x8be930), (8000, 0xfd20), (8360, 0x33e910), (8380, 0x17bb0), (8740, 0x3a890), (15560, 0xb130), (15940, 0x3b538)]) (BlockTree.node (BlockTree.leaf 184000 [(0, 0x32a0), (136040, 0x6978), (136042, 0x10e), (136060, 0x1dcb8), (136061, 0x1d88), (136100, 0x7e90), (136420, 0x158cb8), (136421, 0x5443e), (136422, 0x10e), (136460, 0x1cf890), (136480, 0x1d88), (136800, 0x5942dc), (136801, 0x35106), (136840, 0x2dfa50), (136860, 0xbdd8), (137220, 0x5f514), (144001, 0xa2), (144021, 0xa8c), (144400, 0xa1e50), (144401, 0x2d5a), (152400, 0x32a0), (296420, 0xb6d0), (296421, 0x762), (296441, 0x5a)]) (BlockTree.leaf 480460 [(0, 0x708), (340, 0x3c6cc), (341, 0x7da), (7940, 0x3b10), (7960, 0x10e0), (159940, 0x9), (159960, 0x96), (160340, 0xaf5)]))))
def in_sg76_t5n : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 1 [(0, 0x110ecc), (1, 0x5c102), (2, 0x39030), (3, 0x44ed), (23, 0x79e), (41, 0x6a9b18), (42, 0x2d384), (81, 0xe808), (100, 0x2773b0), (101, 0x7e90), (400, 0x43d8098), (403, 0x10fe), (421, 0x27432c0), (422, 0x204cc), (442, 0x1518), (460, 0x44bec78), (461, 0x8bbf0), (800, 0x8c915dc), (801, 0xbcf26e), (840, 0x337b1c8), (1201, 0x20904), (1220, 0xb2c50), (1240, 0x25f8), (8020, 0x3275d0)]) (BlockTree.leaf 8022 [(0, 0x1efb40), (1, 0x5460), (39, 0x4b8ac0), (59, 0x11670), (379, 0x13bd674), (380, 0x163f50), (419, 0x84be08), (439, 0x17bb0), (799, 0xf8610), (7979, 0xa3bd8), (15979, 0x32a0), (151978, 0x4754), (151979, 0x9b00), (151980, 0x26ac), (151981, 0x2698), (151982, 0x28), (151998, 0x198c), (151999, 0x1248), (152019, 0xca80), (152020, 0x213ea), (152021, 0xa50), (152058, 0x6550e0), (152059, 0x62160), (152098, 0x79d10)])) (BlockTree.node (BlockTree.leaf 160400 [(0, 0x328a34), (1, 0x37f4c4), (20, 0x4d50f8), (22, 0x99f0c), (23, 0x1c2), (40, 0x2154288), (41, 0x22e534), (61, 0x49d40), (80, 0xc3c6c0), (81, 0x3f48), (100, 0x62160), (401, 0x3ddb8), (402, 0x17bb0), (420, 0x967a8a4), (421, 0xeaab0), (441, 0x29ec8), (460, 0xed0210), (480, 0x76a70), (800, 0x2d205c8), (801, 0x5e326), (821, 0x459c), (840, 0x17c7a8), (7620, 0xa8c0), (7621, 0x7620)]) (BlockTree.node (BlockTree.leaf 168022 [(0, 0x6324), (38, 0x140a0), (379, 0x278d0), (380, 0x459c), (398, 0xd7a690), (778, 0x455664), (7978, 0x3f48), (7979, 0x32a0), (8018, 0xe3d0), (8398, 0x17bb0), (151978, 0x10e), (151979, 0x6c), (151980, 0x1b), (151998, 0xdc8), (151999, 0x8ee), (152000, 0x1c2), (152019, 0x1aca), (152058, 0x20f58), (152059, 0x654), (152378, 0x3e670), (152379, 0x27876), (152380, 0xfff), (152418, 0x349824), (152419, 0x1eea6)]) (BlockTree.leaf 320461 [(0, 0x654), (359, 0xa9491c), (360, 0xdd7c), (739, 0x1be54a), (7580, 0x654), (7959, 0x81ba0), (7960, 0x654), (7979, 0x97e0), (8339, 0xfd20), (159939, 0x10a4), (159940, 0xc71), (159941, 0x28), (159979, 0x9e34), (160359, 0x2592c), (160739, 0x3f48), (319979, 0x5a), (320359, 0x5a)]))))
lemma in_sg76_same5p : checkSameTree (2 ^ 48) in_sg76_t5p (BlockTree.leaf 0 (monom5ToFlat 20 in_sg76_m5p)) = true := by decide +kernel
lemma in_sg76_same5n : checkSameTree (2 ^ 48) in_sg76_t5n (BlockTree.leaf 0 (monom5ToFlat 20 in_sg76_m5n)) = true := by decide +kernel
lemma in_sg76_t5_eval {F : Type*} [CommRing F] (B d f g t : F) :
    evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5p -
      evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5n =
    ((((((9720 : F) * B ^ 4 * d * g + (174960 : F) * B ^ 4 * f + (1644300 : F) * B ^ 4 * g + -((9720 : F) * B ^ 3 * d ^ 2 * f) + -((1558440 : F) * B ^ 3 * d ^ 2 * g) + -((17820 : F) * B ^ 3 * d * f * g) + -((732240 : F) * B ^ 3 * d * f) + (390420 : F) * B ^ 3 * d * g ^ 2) +
    (((34003800 : F) * B ^ 3 * d * g + -((133380 : F) * B ^ 3 * f ^ 2) + -((385830 : F) * B ^ 3 * f * g) + (25674300 : F) * B ^ 3 * f + -((16200 : F) * B ^ 3 * g ^ 3) + -((1828170 : F) * B ^ 3 * g ^ 2) + (239760 : F) * B ^ 3 * g * t + -((47318472 : F) * B ^ 3 * g)) + (-((486000 : F) * B ^ 2 * d ^ 4 * g) + (1866240 : F) * B ^ 2 * d ^ 3 * f + (48600 : F) * B ^ 2 * d ^ 3 * g ^ 2 + -((15532560 : F) * B ^ 2 * d ^ 3 * g) + (17820 : F) * B ^ 2 * d ^ 2 * f ^ 2 + -((171720 : F) * B ^ 2 * d ^ 2 * f * g) + -((53981640 : F) * B ^ 2 * d ^ 2 * f) + (3013200 : F) * B ^ 2 * d ^ 2 * g ^ 2))) +
    ((((97200 : F) * B ^ 2 * d ^ 2 * g * t + (128665260 : F) * B ^ 2 * d ^ 2 * g + (5400 : F) * B ^ 2 * d * f ^ 2 * g + (1298700 : F) * B ^ 2 * d * f ^ 2 + -((56700 : F) * B ^ 2 * d * f * g ^ 2) + -((961200 : F) * B ^ 2 * d * f * g) + -((1017360 : F) * B ^ 2 * d * f * t) + (262610640 : F) * B ^ 2 * d * f) + (-((90 : F) * B ^ 2 * d * g ^ 4) + -((153900 : F) * B ^ 2 * d * g ^ 3) + -((11094300 : F) * B ^ 2 * d * g ^ 2) + (3402000 : F) * B ^ 2 * d * g * t + -((157788324 : F) * B ^ 2 * d * g) + (36360 : F) * B ^ 2 * f ^ 3 + -((97200 : F) * B ^ 2 * f ^ 2 * g) + -((12382830 : F) * B ^ 2 * f ^ 2))) +
    (((2010 : F) * B ^ 2 * f * g ^ 3 + (217350 : F) * B ^ 2 * f * g ^ 2 + -((253368 : F) * B ^ 2 * f * g) + (5725080 : F) * B ^ 2 * f * t + -((147396060 : F) * B ^ 2 * f) + (2805 : F) * B ^ 2 * g ^ 4 + (247500 : F) * B ^ 2 * g ^ 3 + -((64800 : F) * B ^ 2 * g ^ 2 * t)) + ((5849820 : F) * B ^ 2 * g ^ 2 + -((4544100 : F) * B ^ 2 * g * t) + (13103964 : F) * B ^ 2 * g + (486000 : F) * B * d ^ 5 * f + -((401760 : F) * B * d ^ 5 * g) + -((16200 : F) * B * d ^ 4 * f * g) + (7079400 : F) * B * d ^ 4 * f + (7560 : F) * B * d ^ 4 * g ^ 2)))) +
    (((-((12830400 : F) * B * d ^ 4 * g) + -((572400 : F) * B * d ^ 3 * f ^ 2) + -((1620 : F) * B * d ^ 3 * f * g ^ 2) + -((302400 : F) * B * d ^ 3 * f * g) + -((97200 : F) * B * d ^ 3 * f * t) + -((72084600 : F) * B * d ^ 3 * f) + (1800 : F) * B * d ^ 3 * g ^ 3 + (1898640 : F) * B * d ^ 3 * g ^ 2) +
    (((64800 : F) * B * d ^ 3 * g * t + (58514400 : F) * B * d ^ 3 * g + -((5400 : F) * B * d ^ 2 * f ^ 3) + (109080 : F) * B * d ^ 2 * f ^ 2 * g + (10800000 : F) * B * d ^ 2 * f ^ 2 + (90 : F) * B * d ^ 2 * f * g ^ 3 + -((126630 : F) * B * d ^ 2 * f * g ^ 2) + -((2286900 : F) * B * d ^ 2 * f * g)) + (-((8699400 : F) * B * d ^ 2 * f * t) + (163162620 : F) * B * d ^ 2 * f + -((90 : F) * B * d ^ 2 * g ^ 4) + -((40500 : F) * B * d ^ 2 * g ^ 3) + -((38880 : F) * B * d ^ 2 * g ^ 2 * t) + -((3446820 : F) * B * d ^ 2 * g ^ 2) + (9169200 : F) * B * d ^ 2 * g * t + -((34947720 : F) * B * d ^ 2 * g)))) +
    (((-((450 : F) * B * d * f ^ 3 * g) + -((132300 : F) * B * d * f ^ 3) + (270 : F) * B * d * f ^ 2 * g ^ 2 + -((630540 : F) * B * d * f ^ 2 * g) + (388800 : F) * B * d * f ^ 2 * t + -((41169600 : F) * B * d * f ^ 2) + (1890 : F) * B * d * f * g ^ 3 + -((1620 : F) * B * d * f * g ^ 2 * t)) + ((345150 : F) * B * d * f * g ^ 2 + (64800 : F) * B * d * f * g * t + (7079040 : F) * B * d * f * g + (38264400 : F) * B * d * f * t + (73769940 : F) * B * d * f + (150 : F) * B * d * g ^ 4 + (4320 : F) * B * d * g ^ 3 * t + (46800 : F) * B * d * g ^ 3)) +
    ((-((531360 : F) * B * d * g ^ 2 * t) + (1412280 : F) * B * d * g ^ 2 + -((97200 : F) * B * d * g * t ^ 2) + -((14132880 : F) * B * d * g * t) + -((5067000 : F) * B * d * g) + -((4350 : F) * B * f ^ 4) + (13995 : F) * B * f ^ 3 * g + (1249200 : F) * B * f ^ 3) + (-((40 : F) * B * f ^ 2 * g ^ 3) + -((4095 : F) * B * f ^ 2 * g ^ 2) + -((17820 : F) * B * f ^ 2 * g * t) + (371790 : F) * B * f ^ 2 * g + -((1458000 : F) * B * f ^ 2 * t) + (11394000 : F) * B * f ^ 2 + -((3185 : F) * B * f * g ^ 3) + (11610 : F) * B * f * g ^ 2 * t))))) +
    ((((-((161910 : F) * B * f * g ^ 2) + -((162000 : F) * B * f * g * t) + -((3667140 : F) * B * f * g) + (32400 : F) * B * f * t ^ 2 + -((20698740 : F) * B * f * t) + -((71139480 : F) * B * f) + (9 : F) * B * g ^ 4 + (15120 : F) * B * g ^ 3 * t) +
    ((-((4260 : F) * B * g ^ 3) + (12960 : F) * B * g ^ 2 * t ^ 2 + (663120 : F) * B * g ^ 2 * t + -((255600 : F) * B * g ^ 2) + (243000 : F) * B * g * t ^ 2 + (5000400 : F) * B * g * t + -((3312180 : F) * B * g) + (498960 : F) * d ^ 6 * f) + (-((498960 : F) * d ^ 6 * g) + -((32400 : F) * d ^ 5 * f ^ 2) + -((2585520 : F) * d ^ 5 * f) + (32400 : F) * d ^ 5 * g ^ 2 + (3557520 : F) * d ^ 5 * g + (1620 : F) * d ^ 4 * f ^ 2 * g + -((59400 : F) * d ^ 4 * f ^ 2) + -((1620 : F) * d ^ 4 * f * g ^ 2)))) +
    (((-((401760 : F) * d ^ 4 * f * g) + -((71280 : F) * d ^ 4 * f * t) + (3607200 : F) * d ^ 4 * f + -((135000 : F) * d ^ 4 * g ^ 2) + (71280 : F) * d ^ 4 * g * t + -((6639840 : F) * d ^ 4 * g) + (5400 : F) * d ^ 3 * f ^ 3 + (51480 : F) * d ^ 3 * f ^ 2 * g) + ((2187000 : F) * d ^ 3 * f ^ 2 + (7560 : F) * d ^ 3 * f * g ^ 2 + (725040 : F) * d ^ 3 * f * g + -((4950720 : F) * d ^ 3 * f * t) + (451440 : F) * d ^ 3 * f + (122040 : F) * d ^ 3 * g ^ 2 + -((82080 : F) * d ^ 3 * g * t) + (2103840 : F) * d ^ 3 * g)) +
    (((450 : F) * d ^ 2 * f ^ 4 + -((2640 : F) * d ^ 2 * f ^ 3 * g) + -((185220 : F) * d ^ 2 * f ^ 3) + (270 : F) * d ^ 2 * f ^ 2 * g ^ 2 + (1620 : F) * d ^ 2 * f ^ 2 * g * t + -((136170 : F) * d ^ 2 * f ^ 2 * g) + (842400 : F) * d ^ 2 * f ^ 2 * t + -((6986520 : F) * d ^ 2 * f ^ 2)) + (-((1620 : F) * d ^ 2 * f * g ^ 2 * t) + -((6858 : F) * d ^ 2 * f * g ^ 2) + (38880 : F) * d ^ 2 * f * g * t + -((51840 : F) * d ^ 2 * f * g) + (58320 : F) * d ^ 2 * f * t ^ 2 + (10180080 : F) * d ^ 2 * f * t + (5762700 : F) * d ^ 2 * f + (27000 : F) * d ^ 2 * g ^ 2)))) +
    (((-((58320 : F) * d ^ 2 * g * t ^ 2) + (265680 : F) * d ^ 2 * g * t + (1293060 : F) * d ^ 2 * g + -((1950 : F) * d * f ^ 4) + (10320 : F) * d * f ^ 3 * g + -((21600 : F) * d * f ^ 3 * t) + (803160 : F) * d * f ^ 3 + -((450 : F) * d * f ^ 2 * g ^ 2)) +
    ((-((25380 : F) * d * f ^ 2 * g * t) + (90270 : F) * d * f ^ 2 * g + -((2030400 : F) * d * f ^ 2 * t) + (1779120 : F) * d * f ^ 2 + (2700 : F) * d * f * g ^ 2 * t + -((2286 : F) * d * f * g ^ 2) + -((30240 : F) * d * f * g * t) + -((4680 : F) * d * f * g)) + ((408240 : F) * d * f * t ^ 2 + -((3306960 : F) * d * f * t) + (5518860 : F) * d * f + -((3528 : F) * d * g ^ 2) + (45360 : F) * d * g * t ^ 2 + -((43200 : F) * d * g * t) + -((6540 : F) * d * g) + (200 : F) * f ^ 5))) +
    (((-((40 : F) * f ^ 4 * g) + -((17645 : F) * f ^ 4) + (480 : F) * f ^ 3 * g * t + -((9880 : F) * f ^ 3 * g) + (38880 : F) * f ^ 3 * t + -((233520 : F) * f ^ 3) + -((27 : F) * f ^ 2 * g ^ 2) + (28710 : F) * f ^ 2 * g * t) + (-((9900 : F) * f ^ 2 * g) + (952560 : F) * f ^ 2 * t + -((377090 : F) * f ^ 2) + (162 : F) * f * g ^ 2 * t + -((108 : F) * f * g ^ 2) + -((12960 : F) * f * g * t ^ 2) + (10800 : F) * f * g * t + -((39680 : F) * f * g))) +
    ((-((12960 : F) * f * t ^ 3) + -((670680 : F) * f * t ^ 2) + (393660 : F) * f * t + -((1117900 : F) * f) + -((270 : F) * g ^ 2) + (12960 : F) * g * t ^ 3 + -((16200 : F) * g * t ^ 2) + (3156 : F) * g * t) + (-((18260 : F) * g))))))) := by
  rw [evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg76_same5p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t, g] in_sg76_same5n]
  simp only [evalRadixTree, shiftList_zero]
  rw [evalRadixFlat_monom5 f d B t g in_sg76_m5p (by decide),
      evalRadixFlat_monom5 f d B t g in_sg76_m5n (by decide)]
  simp only [in_sg76_m5p, in_sg76_m5n, evalMonom5, Nat.cast_ofNat, Nat.cast_one]
  ring

def sg76_t5Rp : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.leaf 2 [(0, 0x155b8), (3, 0xe56b4), (4, 0x30a52), (5, 0x38d60), (6, 0x44ed), (20, 0x3defc0), (26, 0x79e), (40, 0x3180120), (41, 0x39ba090), (42, 0xb48e08), (43, 0x13b1518), (44, 0xb44218)]) (BlockTree.leaf 47 [(0, 0x2efa4), (16, 0x28671420), (17, 0x1cb2f40), (36, 0x1f6bb4c0), (37, 0x8e6af70), (38, 0x22b0ff0), (39, 0x82848), (59, 0x7e90), (75, 0x568a9e080), (76, 0xcc4a64c0), (77, 0x3c9fba0), (115, 0x1d5477f80)])) (BlockTree.node (BlockTree.leaf 163 [(0, 0x87b5680), (239, 0x3fc4308), (242, 0x47ad4ac), (245, 0x10fe), (259, 0x572de9a0), (260, 0x22842de0), (262, 0x3100fb0), (263, 0x2e7b380), (264, 0x20e2c), (280, 0x21045e310), (281, 0xbac8cfe8), (284, 0x1518)]) (BlockTree.leaf 461 [(0, 0x1b4eb96400), (4, 0xe53d730), (5, 0xc6318), (20, 0xe911ca8140), (21, 0x8c77b7c560), (22, 0x11602c4040), (23, 0x166bf8d0), (43, 0x385c200), (59, 0x29b8e22ed00), (60, 0x3062df81480), (61, 0x53c41debc0), (62, 0x14f258280)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 524 [(0, 0x2c7ea0), (19, 0xb4f1e00), (36, 0x2580ac10700), (37, 0x4336e84300), (76, 0x15ff59fa00), (277, 0x136599c0), (279, 0x323482c8), (281, 0xeaa1dc0), (282, 0xf69ac8), (297, 0xad5db94a0), (299, 0x4a419e7e0), (300, 0xa23d0458)]) (BlockTree.leaf 841 [(0, 0x11e91bc6e60), (4, 0x85e0dc8), (5, 0x23dc), (20, 0x6fbc42931c0), (21, 0x27d7ab339a0), (22, 0x2b47e84280), (23, 0x12967410), (43, 0x241ef90), (59, 0x35a51eadb300), (60, 0x12f8eb1e9780), (61, 0x10cb534c480), (62, 0x1d23275c0)])) (BlockTree.node (BlockTree.leaf 904 [(0, 0xed4e0), (19, 0x9159600), (36, 0x188d68d3b400), (37, 0x11b1d944100), (76, 0x3353d1f200), (297, 0xb325b9f40), (299, 0x2d85653c0), (300, 0xd4d5280), (302, 0x20904), (317, 0x1d5cc75e420), (321, 0x7a68e0), (337, 0x1057e0cb8f20)]) (BlockTree.leaf 1242 [(0, 0x32107f26db0), (1, 0x1d05380000), (2, 0x5e51c08), (22, 0xbf53b0), (38, 0x9af7a0d26a80), (39, 0x1cd598a0b240), (40, 0xdaa4197ba0), (41, 0xa61ff760), (61, 0x215ef80), (78, 0x299e59ccb700), (79, 0x101feb6fc00), (118, 0x2bfeb3f400)])))) (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.leaf 1601 [(0, 0xce5613a900), (20, 0xe95a5fa5b60), (21, 0x15bde3e8ab0), (22, 0x5a3451200), (23, 0x117d260), (43, 0x105090), (59, 0xa9f61bf49a00), (60, 0x106210b1b0c0), (61, 0x3f613b4d40), (62, 0x12268ec0), (99, 0x1a6ccce48b00), (100, 0x5eea3d1f00)]) (BlockTree.leaf 1740 [(0, 0x11ec823400), (261, 0x45f6565e1e0), (262, 0x283dda8558), (263, 0x1a764ea8), (300, 0x4eb65231f4a0), (301, 0x37ff812edc0), (302, 0x5d79c4820), (340, 0x73c8c7db200), (341, 0xf1284c300), (380, 0x387cc1200), (680, 0xc7c81c2b820), (681, 0x317e8a7280)])) (BlockTree.node (BlockTree.leaf 2460 [(0, 0xb95959b100), (1, 0xd0918e00), (40, 0x4585da00), (5543, 0x10e0), (5544, 0x2f760), (5545, 0x1e0f0), (5564, 0x292200), (5565, 0xaee9d0), (5566, 0x212dc0), (5567, 0x5460), (5604, 0x1050900), (5605, 0x98aa80)]) (BlockTree.leaf 8083 [(0, 0x14e40e80), (40, 0x25d2080), (318, 0x5418480), (320, 0x518fa60), (322, 0x1ad3990), (323, 0x183990), (338, 0x1084c5000), (340, 0x3efe9c80), (358, 0x10c958cd00), (361, 0x3a17180), (362, 0xd398c0), (378, 0x4f3b6eca00)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 8462 [(0, 0x1b1aeff800), (1, 0x1b0d96c80), (39, 0x378808b000), (40, 0x307e00600), (41, 0x4439a00), (59, 0x8cc8a6400), (60, 0x4b15ae00), (339, 0xec844a80), (341, 0x442acb20), (359, 0x1edae8b400), (362, 0x19f4880), (363, 0x1fd6a0)]) (BlockTree.leaf 8841 [(0, 0xf00e501a00), (1, 0x29b038de00), (2, 0x1ab9f9e60), (40, 0x39b6ff6a00), (41, 0x1f4908800), (42, 0x128a180), (60, 0x196b56e800), (61, 0x320e7400), (360, 0xddbc05d80), (380, 0xe4c60e2800), (381, 0x106ed3ff80), (382, 0x68bf6e00)])) (BlockTree.node (BlockTree.leaf 9261 [(0, 0x444e63a00), (1, 0x7a5c3800), (20, 0xe03612400), (21, 0x857be00), (340, 0x454ac1d380), (341, 0x119914c80), (342, 0x3dbc7e0), (381, 0xde79200), (400, 0x22c2ed000), (6744, 0xa3bd8), (6782, 0xec1e40), (6783, 0x239880)]) (BlockTree.node (BlockTree.leaf 16083 [(0, 0xa02e40), (340, 0x50760c0), (341, 0xbdd80), (379, 0x536d6c00), (380, 0x1405c80), (720, 0x3e92110), (759, 0x66e4d200), (760, 0x58fd40), (1139, 0x19073a00), (7920, 0x38f40), (7922, 0x32a0), (7940, 0x3b5380)]) (BlockTree.leaf 24403 [(0, 0x3564c0)]))))))
def sg76_t5Rn : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.leaf 3 [(0, 0x47b38), (1, 0xac3d4), (6, 0xc8), (20, 0x3848d0), (21, 0xb04078), (22, 0x68bc80), (23, 0x458a30), (24, 0xc7038), (45, 0x1c2), (59, 0x3e99fa0), (62, 0x3600510), (63, 0x49ccf8)]) (BlockTree.leaf 67 [(0, 0x1518), (15, 0xe88dd040), (35, 0x154a38a40), (36, 0xd5cf1e00), (37, 0xc5b12e0), (38, 0x5e86c0), (58, 0xc1020), (75, 0x4f202e080), (76, 0x481e4e00), (115, 0x3e921100), (333, 0xe6a90), (334, 0x17b1820)])) (BlockTree.node (BlockTree.leaf 403 [(0, 0xac0788), (1, 0x47a6fe4), (3, 0xd2b81a), (4, 0x1339e0), (17, 0x4b15ae0), (18, 0x39c603c0), (21, 0x36c36078), (37, 0x999c5a60), (38, 0x186443d60), (39, 0x19ad84e10), (42, 0x1b62e308), (43, 0xe19e34)]) (BlockTree.leaf 460 [(0, 0x973653c00), (2, 0x28629b7000), (3, 0xc5cfebba0), (4, 0x8b20f630), (20, 0x42c169e480), (25, 0x1c013d0), (40, 0x5a352d0700), (41, 0x2e111e6fd80), (42, 0xa776b6c880), (43, 0x8bb877440), (45, 0x8e620), (80, 0x3b1138b7000)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 541 [(0, 0x16626bea400), (1, 0xe677e0c00), (21, 0x57994b00), (39, 0xb74fedce00), (40, 0x271b4aa00), (259, 0x14ee0b10), (261, 0xcd65f90), (263, 0x38cc5af4), (266, 0x8e08), (279, 0x572028060), (281, 0xdb0dc92f0), (284, 0x1cdcb650)]) (BlockTree.leaf 826 [(0, 0x227bbc), (14, 0x84a64d0000), (16, 0xb5f5b6f9d0), (17, 0x23557df820), (18, 0x71e4e6e0), (34, 0x53e28cee300), (39, 0x8f2c80), (54, 0xddb750c7e80), (55, 0x147496dafd80), (56, 0x296d7f02240), (57, 0x111b4791a0), (94, 0x37430851e000)])) (BlockTree.node (BlockTree.leaf 921 [(0, 0x77e3f3a9e80), (1, 0x22cdb3aac0), (21, 0x8dd39e00), (39, 0x487c15d1900), (40, 0x271b4aa00), (279, 0x469160220), (281, 0xb8f166580), (284, 0x31835dc), (299, 0xdb58b555c0), (301, 0xff7c903d10), (302, 0x1ce663f030), (303, 0x1e8ffc28)]) (BlockTree.leaf 1240 [(0, 0xd9c3c269540), (5, 0x4cba8), (20, 0x3ad84199a800), (21, 0x25eb61e99400), (22, 0x2b2cb3cfe80), (23, 0x891cc31e0), (60, 0x7bbc1b8c2f00), (61, 0x918641ff100), (62, 0x1546c4ae40), (82, 0x4a9f0700), (100, 0x5760fabd800), (101, 0xd0918e00)])))) (BlockTree.node (BlockTree.node (BlockTree.node (BlockTree.leaf 1600 [(0, 0x5f8624cda0), (2, 0x6be85c2908), (3, 0x6d718b770), (4, 0x6359214), (5, 0x2ab70), (20, 0xc420c71afc0), (40, 0x5a36235eb880), (41, 0x1a95409cb0e0), (42, 0xfa781d5f10), (43, 0x1473e7cc0), (80, 0x67abd243b080), (81, 0x426b6877900)]) (BlockTree.leaf 1682 [(0, 0x510f2ebc0), (20, 0xb964f00), (38, 0x2b4c8cf5600), (39, 0x172c9e00), (318, 0x3a8adfc1d50), (338, 0x3a6ab3e7d760), (339, 0x6a6543642e0), (340, 0x1a8f132410), (341, 0x5b95b40), (361, 0x8e620), (378, 0x240572588400), (379, 0xc325f78080)])) (BlockTree.node (BlockTree.leaf 2062 [(0, 0x6da72ac0), (38, 0x9c55fde200), (338, 0xd8ec9ac9d50), (339, 0x4a3dcfabc0), (378, 0x4675ec34c80), (379, 0xaffacfd00), (418, 0xd5a350900), (5944, 0xe6730), (5945, 0x97e0), (5961, 0x2576a0), (5981, 0x308d7e0), (5982, 0x9d6980)]) (BlockTree.leaf 8045 [(0, 0x15decf0), (1, 0xe2c20), (18, 0x63ab000), (39, 0x6ac980), (40, 0x35ca0), (58, 0xd7cc880), (357, 0xcce5d40), (377, 0x1a09bd880), (379, 0x35a4080), (380, 0x31c4a00), (381, 0x65f40), (397, 0xb8e53ce80)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 8443 [(0, 0x174595680), (21, 0xd59300), (38, 0x8fa407a600), (39, 0x119b958100), (40, 0x90f67f80), (98, 0x5ddb19800), (359, 0x17eee9100), (361, 0x29b6b60), (362, 0xa0c620), (379, 0x17501ec500), (380, 0x1bc05ef20), (401, 0x3b5380)]) (BlockTree.leaf 8861 [(0, 0x126cc73d400), (1, 0x13ff1b6800), (2, 0x6206f880), (60, 0x5ddb19800), (341, 0xb1bd51e40), (342, 0x7b51d440), (380, 0xb052691b00), (381, 0x5e9f9e180), (382, 0x12cb5a40), (440, 0x1f4908800), (760, 0x1a659f2c00), (761, 0x7d242200)])) (BlockTree.node (BlockTree.leaf 9623 [(0, 0xdb81c0), (18, 0x2eed8cc00), (58, 0x379e4800), (6380, 0x47310), (6381, 0x38f40), (6400, 0x3db300), (6401, 0x3b5380), (6402, 0x63ab0), (6422, 0xe3d0), (6440, 0x1878d80), (6779, 0x401280), (6781, 0x3564c0)]) (BlockTree.node (BlockTree.leaf 16405 [(0, 0x7e90), (17, 0x857be00), (37, 0x40846800), (38, 0x5722a40), (77, 0x19073a00), (397, 0x7822b00), (417, 0x7b78fc00), (418, 0x26eecc0), (457, 0x10af7c00), (797, 0x38504280), (837, 0x2c7ea00), (7638, 0x239880)]) (BlockTree.leaf 24423 [(0, 0xbdd80)]))))))
def gel_sg76_Up : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 3 [(0, 0x3fbc), (1, 0x991a), (2, 0x26ac), (3, 0x2698), (4, 0x28), (42, 0x213ea), (43, 0xa50), (59, 0xa6ce30), (79, 0x1bf6b10), (80, 0x9a5060), (81, 0x56388), (119, 0x2071aa0), (120, 0xc1020), (397, 0xcd08), (398, 0x150f90), (400, 0x5d2a0), (401, 0x36b85c), (417, 0x3564c0), (418, 0x1d6a780), (422, 0x99f0c), (423, 0x1c2), (437, 0x516cd80), (439, 0x2761cd40), (440, 0x9f3f738), (441, 0x30e724), (457, 0x33adbc80), (461, 0x3a020), (477, 0x8afddc40), (478, 0x1fdf33dc0), (479, 0x5632f680), (480, 0x21e5710), (481, 0x3f48), (500, 0xc1020), (517, 0x1fce84600), (518, 0x59cce440), (557, 0x1f490880), (797, 0x11da7d0), (799, 0x3f81be8), (802, 0x17bb0), (817, 0x37bac200), (819, 0x904c2eb8), (820, 0x13becd00), (821, 0x138738), (837, 0x37d43b220), (841, 0x25f80), (857, 0xf9fd3e240), (858, 0xc313a8bc0), (859, 0xf707e2f0)]) (BlockTree.leaf 863 [(0, 0x2032e90), (20, 0x8e620), (37, 0x17c1dc0e00), (38, 0x16ba4a6c0), (77, 0x3e921100), (337, 0x2dfd4760), (339, 0x68db2a28), (340, 0x67df8bc), (341, 0x5e326), (357, 0x5f0e1cd00), (361, 0x459c), (377, 0x2cbc38e580), (378, 0xec324b950), (379, 0x86aa0dd0), (380, 0x4de338), (417, 0x2222ca9d80), (418, 0xf19788c0), (457, 0x29b6b600), (737, 0x29cb915b0), (757, 0x2a48b57d00), (758, 0x515088b70), (759, 0x10b3ef10), (797, 0xf59c78f40), (798, 0x35e155c0), (837, 0xb964f00), (1137, 0xcdad22e18), (1138, 0x46645320), (1177, 0x22debc240), (1178, 0x379e480), (1217, 0x128a180), (7160, 0x22470), (7161, 0x7620), (7162, 0x6324), (7180, 0x76a70), (7220, 0x35ca0), (7539, 0xb621a0), (7541, 0x278d0), (7542, 0x459c), (7559, 0xb499480), (7560, 0x11753d0), (7598, 0x4bd38600), (7599, 0x5017200), (7600, 0x4f1a0), (7619, 0x6ac980), (7939, 0xa9a2c20), (7940, 0x752b50), (7978, 0x4ee2a100), (7979, 0x1f845c0)])) (BlockTree.node (BlockTree.leaf 8861 [(0, 0xed4e000), (1, 0x239880), (360, 0xa6dad80), (361, 0x3b5380), (380, 0x5192d00), (7142, 0x3f48), (7143, 0x32a0), (7182, 0xe3d0), (7541, 0x38f40), (7561, 0x3b5380), (7562, 0x17bb0), (7941, 0x3564c0), (151142, 0x10e), (151143, 0x6c), (151144, 0x1b), (151162, 0xdc8), (151163, 0x8ee), (151164, 0x1c2), (151183, 0x1aca), (151222, 0x20f58), (151223, 0x654), (151542, 0x3067e), (151543, 0x275a6), (151544, 0xfff), (151581, 0xd6cf68), (151582, 0x4604c4), (151583, 0x20ac6), (151603, 0x654), (151620, 0x16570b0), (151621, 0x7779f0), (151660, 0x2c7ea0), (151941, 0x326d60), (151961, 0x50767c8), (151962, 0xbd306c), (151963, 0xe6dc), (152000, 0x148a9b20), (152001, 0x1d33190), (152040, 0x4a2860), (152341, 0x3f73818), (152342, 0x242d36), (152380, 0x17ce5d08), (152381, 0xb964f0), (152420, 0x229b60), (152760, 0x5cedcb8), (152761, 0xed4e0), (152800, 0x4f1a0), (159183, 0x654), (159541, 0x42720)]) (BlockTree.leaf 168422 [(0, 0x466680), (1, 0x81ba0), (2, 0x654), (21, 0x97e0), (380, 0x3e4ae0), (381, 0xfd20), (400, 0x3f480), (151980, 0xa2), (151981, 0x10a4), (151982, 0xc71), (151983, 0x28), (152000, 0x1518), (152020, 0xa320), (152021, 0x9e34), (152060, 0x3f48), (152380, 0xceb8), (152400, 0xd6ce0), (152401, 0x2592c), (152440, 0x5460), (152780, 0xb8e66), (152781, 0x3f48), (152820, 0x1518), (312021, 0x5a), (312401, 0x5a)])))
def gel_sg76_Un : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 2 [(0, 0x12fc), (20, 0x23478), (21, 0x105c0), (22, 0x2d00), (23, 0x1609e), (24, 0x2850), (40, 0x7fe18), (41, 0x1fc830), (42, 0x11ee0), (61, 0x3723f0), (62, 0x89760), (63, 0xc918), (83, 0x654), (100, 0x3b04660), (101, 0x5276a0), (140, 0x58fd40), (400, 0x3791a0), (403, 0x5ac4e), (404, 0x36ab), (420, 0x118e8d0), (421, 0x23bc728), (422, 0x8084a0), (439, 0x8232c30), (443, 0x1aa18), (459, 0xea5d8be0), (460, 0x66d9e0c0), (461, 0x9917220), (498, 0x204c95d00), (499, 0x1680d1880), (500, 0x164d27c0), (520, 0x5eec00), (538, 0xd0918e00), (539, 0x379e480), (799, 0x24fc750), (801, 0x3215ea4), (802, 0xd013a), (819, 0x8ee10e90), (823, 0x1518), (839, 0x63542a5a0), (840, 0x173c882b8), (841, 0xe9aca50), (878, 0x23e709a3c0), (879, 0x74b9d9e80), (880, 0x2bba5ab0), (900, 0xaa1180), (918, 0x594b1d980), (919, 0x2514300), (1199, 0x7c914cf0)]) (BlockTree.leaf 1221 [(0, 0x9a5f92be0), (1, 0x1093f8cc0), (2, 0x3cb3808), (39, 0x480237ab00), (40, 0x6ccdf25a0), (41, 0x11009040), (61, 0x317040), (79, 0x544be5200), (80, 0x62e080), (380, 0x42a0bce70), (381, 0x2627aef4), (382, 0x19170c), (402, 0x25f8), (419, 0x2ed4590760), (420, 0x1deef6c00), (421, 0x1d3da50), (459, 0x1c5d46b80), (799, 0x8fb77f0c0), (800, 0x1f490880), (839, 0x33c18300), (6782, 0xf0), (6783, 0x2a30), (6784, 0x7026), (6785, 0x1e0), (6823, 0x97e0), (6824, 0x654), (6842, 0xd9440), (7180, 0x4ac040), (7182, 0x4871a0), (7200, 0x9d10e80), (7203, 0xfd20), (7220, 0x4e0d0e00), (7221, 0x10a85d80), (7222, 0xbc5c50), (7260, 0x163f500), (7280, 0x857be00), (7580, 0x8c28780), (7600, 0x928ddf00), (7601, 0xc14df00), (7602, 0x4536c0), (7660, 0x58fd400), (7980, 0x41b2f840), (7981, 0x10af7c0), (7982, 0x3a890), (8040, 0xed4e00), (14802, 0xb130), (15182, 0x3b538), (15221, 0x239880)])) (BlockTree.node (BlockTree.leaf 16822 [(0, 0xbdd80), (7181, 0x32a0), (143221, 0x6978), (143223, 0x10e), (143241, 0x1dcb8), (143242, 0x1d88), (143281, 0x7e90), (143579, 0xb64), (143580, 0x12b88), (143599, 0x23988), (143600, 0x6a590), (143601, 0x239c40), (143602, 0x5731e), (143603, 0x10e), (143619, 0x23be78), (143639, 0xa17fc0), (143640, 0x13970a0), (143641, 0x21c000), (143661, 0x5cd0), (143679, 0xde7920), (143680, 0x4f1a0), (143979, 0xf33cc), (143981, 0x65d4b6), (143982, 0x37b36), (143999, 0x1fa00b8), (144019, 0xf361aa0), (144020, 0x639fa98), (144021, 0x34dba4), (144041, 0xd2f0), (144059, 0x6e76cf0), (144060, 0x1a5e0), (144379, 0x1aa093c), (144399, 0x1b4e5a78), (144400, 0x3a6cc98), (144401, 0x7cc2c), (144439, 0x4882800), (144779, 0xc302f94), (144780, 0x42bdf0), (144819, 0xc693f0), (151182, 0xa2), (151202, 0xa8c), (151581, 0xa1e50), (151582, 0x2d5a), (151620, 0x15c0c0), (151640, 0xbdd80), (152020, 0x3f480), (159581, 0x32a0), (303601, 0xb6d0)]) (BlockTree.leaf 320424 [(0, 0x762), (20, 0x5a), (38, 0xd2f0), (39, 0x708), (379, 0x3c6cc), (380, 0x7da), (418, 0x89fd0), (798, 0x2f058), (7979, 0x3b10), (7999, 0x10e0), (159979, 0x9), (159999, 0x96), (160379, 0xaf5)])))
def gel_sg76_Wp : BlockTree := (BlockTree.leaf 4 [(0, 0x1)])
def gel_sg76_Wn : BlockTree := (BlockTree.leaf 0 [])
def gel_sg76_Gp : BlockTree := (BlockTree.leaf 0 [])
def gel_sg76_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
lemma gel_sg76_cert : checkComb2Tree (2 ^ 72) 5 20
    [7, 8, 5, 3, 3] [1, 2, 1, 0, 1] [4, 0, 0, 0, 0] [5, 6, 4, 3, 4] [0, 0, 0, 0, 0] [9, 10, 6, 3, 0]
    gel_sg76_Up gel_sg76_Un fgpiv_t5p fgpiv_t5n
    gel_sg76_Wp gel_sg76_Wn in_sg76_t5p in_sg76_t5n
    gel_sg76_Gp gel_sg76_Gn sg76_t5Rp sg76_t5Rn = true := by
  decide +kernel

def sg76_tp : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 2 [(0, 0x155b8), (3, 0xe56b4), (4, 0x30a52), (5, 0x38d60), (6, 0x44ed), (60, 0x3defc0), (66, 0x79e), (120, 0x3180120), (121, 0x39ba090), (122, 0xb48e08), (123, 0x13b1518), (124, 0xb44218), (125, 0x2efa4), (181, 0x28671420), (182, 0x1cb2f40), (241, 0x1f6bb4c0), (242, 0x8e6af70), (243, 0x22b0ff0), (244, 0x82848), (304, 0x7e90), (360, 0x568a9e080), (361, 0xcc4a64c0), (362, 0x3c9fba0), (480, 0x1d5477f80), (481, 0x87b5680), (3600, 0x3fc4308), (3603, 0x47ad4ac), (3606, 0x10fe), (3660, 0x572de9a0), (3661, 0x22842de0), (3663, 0x3100fb0), (3664, 0x2e7b380), (3665, 0x20e2c), (3721, 0x21045e310), (3722, 0xbac8cfe8), (3725, 0x1518), (3779, 0x1b4eb96400), (3783, 0xe53d730), (3784, 0xc6318), (3839, 0xe911ca8140), (3840, 0x8c77b7c560), (3841, 0x11602c4040), (3842, 0x166bf8d0), (3902, 0x385c200), (3958, 0x29b8e22ed00), (3959, 0x3062df81480), (3960, 0x53c41debc0), (3961, 0x14f258280)]) (BlockTree.leaf 3964 [(0, 0x2c7ea0), (59, 0xb4f1e00), (116, 0x2580ac10700), (117, 0x4336e84300), (236, 0x15ff59fa00), (3237, 0x136599c0), (3239, 0x323482c8), (3241, 0xeaa1dc0), (3242, 0xf69ac8), (3297, 0xad5db94a0), (3299, 0x4a419e7e0), (3300, 0xa23d0458), (3357, 0x11e91bc6e60), (3361, 0x85e0dc8), (3362, 0x23dc), (3417, 0x6fbc42931c0), (3418, 0x27d7ab339a0), (3419, 0x2b47e84280), (3420, 0x12967410), (3480, 0x241ef90), (3536, 0x35a51eadb300), (3537, 0x12f8eb1e9780), (3538, 0x10cb534c480), (3539, 0x1d23275c0), (3540, 0xed4e0), (3599, 0x9159600), (3656, 0x188d68d3b400), (3657, 0x11b1d944100), (3776, 0x3353d1f200), (6837, 0xb325b9f40), (6839, 0x2d85653c0), (6840, 0xd4d5280), (6842, 0x20904), (6897, 0x1d5cc75e420), (6901, 0x7a68e0), (6957, 0x1057e0cb8f20), (6958, 0x32107f26db0), (6959, 0x1d05380000), (6960, 0x5e51c08), (7020, 0xbf53b0), (7076, 0x9af7a0d26a80), (7077, 0x1cd598a0b240), (7078, 0xdaa4197ba0), (7079, 0xa61ff760), (7139, 0x215ef80), (7196, 0x299e59ccb700), (7197, 0x101feb6fc00), (7316, 0x2bfeb3f400)])) (BlockTree.node (BlockTree.leaf 14401 [(0, 0xce5613a900), (60, 0xe95a5fa5b60), (61, 0x15bde3e8ab0), (62, 0x5a3451200), (63, 0x117d260), (123, 0x105090), (179, 0xa9f61bf49a00), (180, 0x106210b1b0c0), (181, 0x3f613b4d40), (182, 0x12268ec0), (299, 0x1a6ccce48b00), (300, 0x5eea3d1f00), (419, 0x11ec823400), (3600, 0x45f6565e1e0), (3601, 0x283dda8558), (3602, 0x1a764ea8), (3719, 0x4eb65231f4a0), (3720, 0x37ff812edc0), (3721, 0x5d79c4820), (3839, 0x73c8c7db200), (3840, 0xf1284c300), (3959, 0x387cc1200), (7259, 0xc7c81c2b820), (7260, 0x317e8a7280), (7379, 0xb95959b100), (7380, 0xd0918e00), (7499, 0x4585da00), (201602, 0x10e0), (201603, 0x2f760), (201604, 0x1e0f0), (201663, 0x292200), (201664, 0xaee9d0), (201665, 0x212dc0), (201666, 0x5460), (201783, 0x1050900), (201784, 0x98aa80), (201842, 0x14e40e80), (201962, 0x25d2080), (205200, 0x5418480), (205202, 0x518fa60), (205204, 0x1ad3990), (205205, 0x183990), (205260, 0x1084c5000), (205262, 0x3efe9c80), (205320, 0x10c958cd00), (205323, 0x3a17180), (205324, 0xd398c0), (205380, 0x4f3b6eca00)]) (BlockTree.node (BlockTree.leaf 219782 [(0, 0x1b1aeff800), (1, 0x1b0d96c80), (119, 0x378808b000), (120, 0x307e00600), (121, 0x4439a00), (179, 0x8cc8a6400), (180, 0x4b15ae00), (3419, 0xec844a80), (3421, 0x442acb20), (3479, 0x1edae8b400), (3482, 0x19f4880), (3483, 0x1fd6a0), (3539, 0xf00e501a00), (3540, 0x29b038de00), (3541, 0x1ab9f9e60), (3659, 0x39b6ff6a00), (3660, 0x1f4908800), (3661, 0x128a180), (3719, 0x196b56e800), (3720, 0x320e7400), (7019, 0xddbc05d80), (7079, 0xe4c60e2800), (7080, 0x106ed3ff80), (7081, 0x68bf6e00), (7199, 0x444e63a00), (7200, 0x7a5c3800), (7259, 0xe03612400), (7260, 0x857be00), (10619, 0x454ac1d380), (10620, 0x119914c80), (10621, 0x3dbc7e0), (10740, 0xde79200), (10799, 0x22c2ed000), (212223, 0xa3bd8), (212341, 0xec1e40), (212342, 0x239880), (212461, 0xa02e40), (215881, 0x50760c0), (215882, 0xbdd80), (216000, 0x536d6c00), (216001, 0x1405c80), (219421, 0x3e92110), (219540, 0x66e4d200), (219541, 0x58fd40), (223080, 0x19073a00), (428221, 0x38f40), (428223, 0x32a0), (428281, 0x3b5380)]) (BlockTree.leaf 651603 [(0, 0x3564c0)]))))
def sg76_tn : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 3 [(0, 0x47b38), (1, 0xac3d4), (6, 0xc8), (60, 0x3848d0), (61, 0xb04078), (62, 0x68bc80), (63, 0x458a30), (64, 0xc7038), (125, 0x1c2), (179, 0x3e99fa0), (182, 0x3600510), (183, 0x49ccf8), (184, 0x1518), (239, 0xe88dd040), (299, 0x154a38a40), (300, 0xd5cf1e00), (301, 0xc5b12e0), (302, 0x5e86c0), (362, 0xc1020), (419, 0x4f202e080), (420, 0x481e4e00), (539, 0x3e921100), (3597, 0xe6a90), (3598, 0x17b1820), (3600, 0xac0788), (3601, 0x47a6fe4), (3603, 0xd2b81a), (3604, 0x1339e0), (3657, 0x4b15ae0), (3658, 0x39c603c0), (3661, 0x36c36078), (3717, 0x999c5a60), (3718, 0x186443d60), (3719, 0x19ad84e10), (3722, 0x1b62e308), (3723, 0xe19e34), (3777, 0x973653c00), (3779, 0x28629b7000), (3780, 0xc5cfebba0), (3781, 0x8b20f630), (3837, 0x42c169e480), (3842, 0x1c013d0), (3897, 0x5a352d0700), (3898, 0x2e111e6fd80), (3899, 0xa776b6c880), (3900, 0x8bb877440), (3902, 0x8e620), (4017, 0x3b1138b7000)]) (BlockTree.leaf 4021 [(0, 0x16626bea400), (1, 0xe677e0c00), (61, 0x57994b00), (119, 0xb74fedce00), (120, 0x271b4aa00), (3179, 0x14ee0b10), (3181, 0xcd65f90), (3183, 0x38cc5af4), (3186, 0x8e08), (3239, 0x572028060), (3241, 0xdb0dc92f0), (3244, 0x1cdcb650), (3245, 0x227bbc), (3299, 0x84a64d0000), (3301, 0xb5f5b6f9d0), (3302, 0x23557df820), (3303, 0x71e4e6e0), (3359, 0x53e28cee300), (3364, 0x8f2c80), (3419, 0xddb750c7e80), (3420, 0x147496dafd80), (3421, 0x296d7f02240), (3422, 0x111b4791a0), (3539, 0x37430851e000), (3540, 0x77e3f3a9e80), (3541, 0x22cdb3aac0), (3601, 0x8dd39e00), (3659, 0x487c15d1900), (3660, 0x271b4aa00), (6779, 0x469160220), (6781, 0xb8f166580), (6784, 0x31835dc), (6839, 0xdb58b555c0), (6841, 0xff7c903d10), (6842, 0x1ce663f030), (6843, 0x1e8ffc28), (6899, 0xd9c3c269540), (6904, 0x4cba8), (6959, 0x3ad84199a800), (6960, 0x25eb61e99400), (6961, 0x2b2cb3cfe80), (6962, 0x891cc31e0), (7079, 0x7bbc1b8c2f00), (7080, 0x918641ff100), (7081, 0x1546c4ae40), (7141, 0x4a9f0700), (7199, 0x5760fabd800), (7200, 0xd0918e00)])) (BlockTree.node (BlockTree.leaf 14400 [(0, 0x5f8624cda0), (2, 0x6be85c2908), (3, 0x6d718b770), (4, 0x6359214), (5, 0x2ab70), (60, 0xc420c71afc0), (120, 0x5a36235eb880), (121, 0x1a95409cb0e0), (122, 0xfa781d5f10), (123, 0x1473e7cc0), (240, 0x67abd243b080), (241, 0x426b6877900), (242, 0x510f2ebc0), (302, 0xb964f00), (360, 0x2b4c8cf5600), (361, 0x172c9e00), (3600, 0x3a8adfc1d50), (3660, 0x3a6ab3e7d760), (3661, 0x6a6543642e0), (3662, 0x1a8f132410), (3663, 0x5b95b40), (3723, 0x8e620), (3780, 0x240572588400), (3781, 0xc325f78080), (3782, 0x6da72ac0), (3900, 0x9c55fde200), (7200, 0xd8ec9ac9d50), (7201, 0x4a3dcfabc0), (7320, 0x4675ec34c80), (7321, 0xaffacfd00), (7440, 0xd5a350900), (201606, 0xe6730), (201607, 0x97e0), (201663, 0x2576a0), (201723, 0x308d7e0), (201724, 0x9d6980), (201725, 0x15decf0), (201726, 0xe2c20), (201783, 0x63ab000), (201844, 0x6ac980), (201845, 0x35ca0), (201903, 0xd7cc880), (205202, 0xcce5d40), (205262, 0x1a09bd880), (205264, 0x35a4080), (205265, 0x31c4a00), (205266, 0x65f40), (205322, 0xb8e53ce80)]) (BlockTree.node (BlockTree.leaf 219723 [(0, 0x174595680), (61, 0xd59300), (118, 0x8fa407a600), (119, 0x119b958100), (120, 0x90f67f80), (298, 0x5ddb19800), (3479, 0x17eee9100), (3481, 0x29b6b60), (3482, 0xa0c620), (3539, 0x17501ec500), (3540, 0x1bc05ef20), (3601, 0x3b5380), (3658, 0x126cc73d400), (3659, 0x13ff1b6800), (3660, 0x6206f880), (3838, 0x5ddb19800), (7079, 0xb1bd51e40), (7080, 0x7b51d440), (7198, 0xb052691b00), (7199, 0x5e9f9e180), (7200, 0x12cb5a40), (7378, 0x1f4908800), (10738, 0x1a659f2c00), (10739, 0x7d242200), (10740, 0xdb81c0), (10798, 0x2eed8cc00), (10918, 0x379e4800), (212280, 0x47310), (212281, 0x38f40), (212340, 0x3db300), (212341, 0x3b5380), (212342, 0x63ab0), (212402, 0xe3d0), (212460, 0x1878d80), (215879, 0x401280), (215881, 0x3564c0), (215882, 0x7e90), (215939, 0x857be00), (215999, 0x40846800), (216000, 0x5722a40), (216119, 0x19073a00), (219479, 0x7822b00), (219539, 0x7b78fc00), (219540, 0x26eecc0), (219659, 0x10af7c00), (223079, 0x38504280), (223199, 0x2c7ea00), (428400, 0x239880)]) (BlockTree.leaf 651663 [(0, 0xbdd80)]))))
lemma sg76_rk_p : checkSameTree (2 ^ 72) (rekeyTree4 20 60 sg76_t5Rp) sg76_tp = true := by decide +kernel
lemma sg76_rk_n : checkSameTree (2 ^ 72) (rekeyTree4 20 60 sg76_t5Rn) sg76_tn = true := by decide +kernel
lemma gel_sg76_step {F : Type*} [Field F] [CharZero F]
    {B d f g t : F} (hf : f ≠ 0)
    (hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0)
    (hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5n = 0) :
    evalRadixTree 4 60 ![f, d, B, t] sg76_tp - evalRadixTree 4 60 ![f, d, B, t] sg76_tn = 0 := by
  have hc := comb2_tree_identity ![f, d, B, t, g] gel_sg76_cert
  rw [hfg5, hin5, mul_zero, mul_zero, add_zero] at hc
  have hGne : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg76_Gp -
      evalRadixTree 5 20 ![f, d, B, t, g] gel_sg76_Gn ≠ 0 := by
    have heq : evalRadixTree 5 20 ![f, d, B, t, g] gel_sg76_Gp -
        evalRadixTree 5 20 ![f, d, B, t, g] gel_sg76_Gn = (-1 : F) * f ^ 0 := by
      simp only [gel_sg76_Gp, gel_sg76_Gn, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_five, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num; try ring
    rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)
  have hr5 := (mul_eq_zero.mp hc.symm).resolve_left hGne
  rw [evalRadixTree_drop5to4 (b₀ := 9) (b₁ := 10) (b₂ := 6) (b₃ := 3) f d B t g sg76_t5Rp (by decide),
      evalRadixTree_drop5to4 (b₀ := 9) (b₁ := 10) (b₂ := 6) (b₃ := 3) f d B t g sg76_t5Rn (by decide),
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg76_t5Rp,
      ← evalRadixTree_rekey4 (D₂ := 60) (by decide) (by decide) ![f, d, B, t] sg76_t5Rn,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg76_rk_p,
      evalRadixTree_eq_of_checkSameTree ![f, d, B, t] sg76_rk_n] at hr5
  exact hr5

def treeS0_p : BlockTree := (BlockTree.leaf 2 [(0, 0xb4), (2, 0xe8), (60, 0x930), (62, 0x9d8), (63, 0xf0), (182, 0x78), (240, 0x15f90), (3600, 0x2e68), (3602, 0xc26), (3603, 0x28), (3660, 0x1bb70), (3780, 0x60ae0), (3838, 0x2cae160), (3958, 0x58fd40), (7200, 0x202b0), (7320, 0x32190), (7378, 0x61c3bc0), (7498, 0x58fd40), (10860, 0x4d58), (10918, 0x412a850), (11038, 0x1da9c0), (14458, 0xc839d0), (14578, 0x34bc0)])
def treeS0_n : BlockTree := (BlockTree.leaf 5 [(0, 0xc8), (1, 0x5), (117, 0x4650), (119, 0x9d8), (177, 0x13dd0), (297, 0x5460), (3595, 0x16c8), (3655, 0x47310), (3659, 0x654), (3715, 0x477cf0), (3717, 0x9f858), (3775, 0x142ff80), (3837, 0x9ab0), (3895, 0x1bcf240), (7195, 0x40128), (7199, 0x42), (7255, 0x849810), (7257, 0x8a6d8), (7315, 0x3ea9cc0), (7377, 0x2a30), (7435, 0x2b91520), (10795, 0x3c1158), (10797, 0x15c0c), (10855, 0x3ce6eb0), (10975, 0x13c6800), (14395, 0x12c56b8), (14515, 0x2c7ea0)])
def telim0_Up : BlockTree := (BlockTree.leaf 120 [(0, 0xb4), (3540, 0x3c)])
def telim0_Un : BlockTree := (BlockTree.leaf 0 [(0, 0x12), (60, 0x12c), (3600, 0x10e)])
def telim0_Wp : BlockTree := (BlockTree.leaf 3 [(0, 0x1)])
def telim0_Wn : BlockTree := (BlockTree.leaf 0 [])
def telim0_Gp : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def telim0_Gn : BlockTree := (BlockTree.leaf 0 [])
lemma telim0_cert : checkComb2Tree (2 ^ 48) 4 60
    [0, 2, 1, 0] [4, 4, 3, 1] [3, 0, 0, 0] [3, 4, 2, 1] [0, 0, 0, 0] [6, 6, 4, 0]
    telim0_Up telim0_Un sg0_tp sg0_tn
    telim0_Wp telim0_Wn sg1_tp sg1_tn
    telim0_Gp telim0_Gn treeS0_p treeS0_n = true := by
  decide +kernel

lemma telim0_G_ne {F : Type*} [Field F] [CharZero F] {B d f t : F} (hf : f ≠ 0) :
    evalRadixTree 4 60 ![f, d, B, t] telim0_Gp - evalRadixTree 4 60 ![f, d, B, t] telim0_Gn ≠ 0 := by
  have heq : evalRadixTree 4 60 ![f, d, B, t] telim0_Gp - evalRadixTree 4 60 ![f, d, B, t] telim0_Gn =
      (1 : F) * f ^ 0 := by
    simp only [telim0_Gp, telim0_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_castSucc, Fin.isValue, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)

def treeS1_p : BlockTree := (BlockTree.leaf 2 [(0, 0x21c), (3, 0xf0), (4, 0x19), (60, 0x1b90), (61, 0x2ee0), (121, 0x13dd0), (122, 0x3d68), (123, 0x78), (240, 0x41eb0), (241, 0x8ca0), (3599, 0x7e90), (3600, 0x8b38), (3659, 0xfe2e0), (3660, 0x53250), (3661, 0x6a590), (3662, 0x56f4), (3719, 0x6baa80), (3780, 0x1220a0), (3781, 0xce40), (3838, 0x860a420), (3839, 0xf73140), (3958, 0x10af7c0), (7199, 0xebb90), (7200, 0x60810), (7201, 0x2e248), (7202, 0xa92), (7259, 0xdecd80), (7320, 0x964b0), (7321, 0x2a30), (7378, 0x1254b340), (7379, 0x135d080), (7498, 0x10af7c0), (10799, 0x6c4530), (10860, 0xe808), (10918, 0xc37f8f0), (10919, 0x697800), (11038, 0x58fd40), (14458, 0x258ad70), (14459, 0x9e340), (14578, 0x9e340)])
def treeS1_n : BlockTree := (BlockTree.leaf 3 [(0, 0x310), (1, 0x390), (61, 0x1cc8), (62, 0x3c0), (119, 0xd2f0), (179, 0x3b970), (180, 0x1d4c0), (181, 0xf78), (299, 0xfd20), (3597, 0x4458), (3600, 0x93d0), (3601, 0x3926), (3602, 0x1a4), (3657, 0xd5930), (3717, 0xd676d0), (3719, 0x1de908), (3720, 0x60ae0), (3721, 0x870), (3777, 0x3c8fe80), (3778, 0x13db980), (3839, 0x1d010), (3897, 0x536d6c0), (3898, 0x3b5380), (7197, 0xc0378), (7257, 0x18dc830), (7259, 0x19f488), (7260, 0x21660), (7317, 0xbbfd640), (7318, 0x2096940), (7379, 0x7e90), (7437, 0x82b3f60), (7438, 0x317040), (10797, 0xb43408), (10799, 0x41424), (10800, 0x19c8), (10857, 0xb6b4c10), (10858, 0xe7b3a0), (10977, 0x3b53800), (10978, 0xd2f00), (14397, 0x3850428), (14398, 0x163f50), (14517, 0x857be0), (14518, 0x11940)])
def telim1_Up : BlockTree := (BlockTree.leaf 1 [(0, 0x36), (60, 0x384), (61, 0x78), (3600, 0x32a), (3601, 0x14)])
def telim1_Un : BlockTree := (BlockTree.leaf 2 [(0, 0x64), (1, 0x3), (119, 0x21c), (3659, 0xb4)])
def telim1_Wp : BlockTree := (BlockTree.leaf 3 [(0, 0x2)])
def telim1_Wn : BlockTree := (BlockTree.leaf 0 [])
def telim1_Gp : BlockTree := (BlockTree.leaf 0 [])
def telim1_Gn : BlockTree := (BlockTree.leaf 1 [(0, 0x1)])
lemma telim1_cert : checkComb2Tree (2 ^ 48) 4 60
    [3, 2, 1, 0] [4, 4, 3, 1] [3, 0, 0, 0] [4, 4, 3, 1] [1, 0, 0, 0] [6, 6, 4, 0]
    telim1_Up telim1_Un sg0_tp sg0_tn
    telim1_Wp telim1_Wn sg2_tp sg2_tn
    telim1_Gp telim1_Gn treeS1_p treeS1_n = true := by
  decide +kernel

lemma telim1_G_ne {F : Type*} [Field F] [CharZero F] {B d f t : F} (hf : f ≠ 0) :
    evalRadixTree 4 60 ![f, d, B, t] telim1_Gp - evalRadixTree 4 60 ![f, d, B, t] telim1_Gn ≠ 0 := by
  have heq : evalRadixTree 4 60 ![f, d, B, t] telim1_Gp - evalRadixTree 4 60 ![f, d, B, t] telim1_Gn =
      (-1 : F) * f ^ 1 := by
    simp only [telim1_Gp, telim1_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_castSucc, Fin.isValue, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 1 hf)

def treeS2_p : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 5 [(0, 0x2148), (2, 0x1f24), (3, 0x20a0), (63, 0x21bb8), (64, 0x206c), (65, 0x32), (119, 0x3a59c0), (121, 0x78cf0), (179, 0x9b9100), (180, 0x1224240), (181, 0x37ccb0), (182, 0x1b4ec0), (183, 0xe808), (240, 0x2ccdba0), (241, 0x1b03f0), (243, 0x5a0), (359, 0x19bd2900), (360, 0x39ada00), (361, 0x13c680), (479, 0x1da9c00), (3597, 0x155b80), (3600, 0x13bd98), (3602, 0xa7b10), (3603, 0x5527e), (3604, 0x1ffe), (3657, 0x3defc00), (3717, 0x31801200), (3718, 0x102de3c0), (3719, 0x10b1a070), (3720, 0x4c88ee0), (3721, 0x4b15c48), (3722, 0x997e00), (3723, 0x19aa0), (3778, 0x158863e00), (3779, 0x13295a0), (3780, 0x196cf5c0), (3783, 0x168), (3838, 0x2ed21c880), (3899, 0xa378ae80), (3900, 0x104c9b80), (3901, 0x26e440), (3957, 0x568a9e0800), (3958, 0xcfe6fdf00), (4077, 0x1d5477f800), (4078, 0xd0918e00), (7196, 0xf04560), (7197, 0x7ef1740), (7200, 0x1ae7e68)]) (BlockTree.leaf 7209 [(0, 0x3c), (52, 0x3d71bdc0), (53, 0x13102bc00), (57, 0x43d80c8), (58, 0x4b0a80), (59, 0x42f0), (112, 0x5aba32400), (113, 0xbb970d900), (114, 0x2f4392a00), (115, 0x15833f190), (116, 0x66527b80), (172, 0x356787ea00), (174, 0x206e8b1300), (232, 0x5a352d0700), (235, 0x1ebae5c80), (236, 0x167f9520), (237, 0xf5370), (293, 0x30f594ae000), (294, 0x3b3914d100), (351, 0x3e9553463800), (352, 0x52b1b5cd000), (413, 0x8e165bf000), (414, 0x1bcf24000), (471, 0x38410218a800), (472, 0x149f645a600), (591, 0x20ff06f7000), (3592, 0x382034a0), (3593, 0xf0857280), (3597, 0x10cc56c), (3598, 0x4e90c), (3652, 0xaa3124000), (3653, 0x17c05b9f00), (3654, 0xc19d0a00), (3655, 0x164e018b0), (3656, 0x3f3a2840), (3712, 0x9fefadef00), (3713, 0x3f02f8b600), (3714, 0x3f54c2e500), (3717, 0x23dc0), (3772, 0x219ec187600), (3775, 0x14245f0e0), (3776, 0x78eb140), (3777, 0x7e90), (3833, 0x5ef54df2200), (3834, 0x454a868000), (3891, 0x10ec2f0dcd800), (3892, 0xf6b2905c000), (3953, 0xa3d0301000)])) (BlockTree.node (BlockTree.leaf 11163 [(0, 0x121adb700), (57, 0x9f05fa74a000), (58, 0x28f0921f800), (177, 0x36fe60f1000), (3238, 0x4e7ca97c0), (3239, 0xb704d8200), (3241, 0x38fd7e00), (3242, 0x8e01c28), (3243, 0x90e34), (3244, 0x6c), (3298, 0x9aa6e75680), (3299, 0x709e044700), (3300, 0x2b28eb8f40), (3303, 0x18858), (3358, 0x3cc94d1d800), (3361, 0x4529bb30), (3362, 0x92aae0), (3419, 0x4763a0ca800), (3420, 0x1e075fc600), (3477, 0x1bdc403748c00), (3478, 0x10ea8f135300), (3539, 0x4ba46eec00), (3540, 0x4bb3e200), (3597, 0xa7ebf02f8800), (3598, 0x1df0e522800), (3717, 0x24a995f6000), (6838, 0x3081214740), (6839, 0x2cdff4fe00), (6840, 0x9943eb820), (6898, 0x2bbf59a9300), (6901, 0x56bbcf0), (6959, 0x163e7186e00), (6960, 0x4bc355140), (6961, 0xfd20), (7017, 0x15c2fb0b99000), (7018, 0x85a6ce2c600), (7079, 0xf10338000), (7080, 0x6f3c900), (7137, 0x52bda8ce7800), (7138, 0xa492da0c00), (7257, 0xc388752000), (10438, 0xafb46b7ce0), (10499, 0x25654c2900), (10500, 0x263cd180), (10557, 0x7ffd3a041700), (10558, 0x1cc7af51c00), (10619, 0x10cd25c00), (10677, 0x1345f3473000)]) (BlockTree.leaf 21841 [(0, 0x1ab46a1200), (119, 0x2096be3000), (3419, 0x11667cac4100), (3420, 0x20ff06f700), (3539, 0x1b7f3078800), (3540, 0x1a1231c00), (3659, 0x22c2ed000)])))
def treeS2_n : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 4 [(0, 0x5460), (2, 0x1404), (5, 0xe0a), (6, 0x73), (60, 0x31ec0), (61, 0x4dcd0), (62, 0x11798), (63, 0x30d10), (121, 0x137220), (123, 0x191d18), (124, 0x317b8), (125, 0xbb8), (240, 0x6cd8d80), (243, 0x44fe8), (300, 0xd70eb00), (301, 0x66f4a40), (302, 0x45df80), (303, 0x119d0), (420, 0xc5c1000), (421, 0x9e3400), (3599, 0xba0c0), (3600, 0x272028), (3602, 0x149964), (3606, 0x5), (3659, 0xd19e80), (3660, 0x14c9e20), (3661, 0xafde80), (3662, 0x114acd0), (3663, 0xa373b8), (3664, 0x7f260), (3665, 0x640), (3778, 0x3e99fa00), (3782, 0x2501e80), (3783, 0x1afe50), (3838, 0xe88dd0400), (3840, 0xc1fcf320), (3841, 0x283d54a0), (3842, 0x3386a0), (3843, 0x106f8), (3898, 0x154a38a400), (3899, 0xc9850ce00), (3960, 0x18c20340), (3961, 0x1cd6d00), (4018, 0x4f202e0800), (4019, 0x56e750800), (4020, 0x43fa580), (4138, 0x3e9211000), (7196, 0x159fd80)]) (BlockTree.leaf 7203 [(0, 0x38e1040), (1, 0x553de80), (3, 0xf88158), (4, 0x5b4724), (5, 0x187f8), (57, 0x70a08500), (60, 0x3163fd40), (61, 0x17ae7150), (62, 0x124df190), (117, 0xe66a87900), (123, 0xe71ff8), (124, 0xb9268), (177, 0xe2d17da000), (179, 0x13f98b9400), (181, 0x38c466240), (182, 0x5db19240), (183, 0x3518d0), (184, 0x1950), (237, 0x64221ed6c00), (239, 0x19e9af89000), (240, 0x4cf6507b00), (297, 0x874fc38a800), (298, 0x32110f6b600), (301, 0x2d620ac0), (302, 0x1819ec0), (359, 0x20793219c00), (360, 0x121adb7000), (361, 0x44988c0), (417, 0x5899d5128000), (418, 0x3c01134d800), (479, 0xcb5ab7400), (537, 0x112f7e4b5000), (538, 0x2bfeb3f400), (3597, 0x655d4480), (3600, 0x4109e3e0), (3601, 0x2df7ffb0), (3602, 0x9a677d8), (3605, 0xc6), (3657, 0x1a4f18ab00), (3663, 0x52878), (3664, 0x11d30), (3717, 0x27e38470000), (3721, 0x330603a50), (3722, 0x2e544a60), (3777, 0x18fd732d5800), (3779, 0x42b7ef73c00), (3780, 0x7307dfc300), (3837, 0x3f09aaddd400)])) (BlockTree.node (BlockTree.leaf 11041 [(0, 0xb481f5e8900), (3, 0x11ece120), (4, 0x4a2860), (61, 0x312a6b0c000), (62, 0xfea0a1a00), (63, 0x21fd2c0), (119, 0x1345f34730000), (120, 0x946bfad3400), (181, 0xb14885800), (239, 0x266188fd8800), (240, 0x41fe0dee00), (3359, 0xbe0ee0700), (3362, 0xa526cbe0), (3419, 0x24ca6f72200), (3423, 0xe161c470), (3424, 0x6531c30), (3479, 0x243f1e384600), (3481, 0x3f872fc6700), (3482, 0x3f497a5e80), (3539, 0x97f740c9c000), (3540, 0xedbddfb5a00), (3543, 0xe41380), (3601, 0x1cf29d7e200), (3602, 0x568a9e080), (3603, 0x735b40), (3659, 0x195fd69cfc800), (3660, 0x865659bfa00), (3721, 0x40e354000), (3779, 0x201463374000), (3780, 0x271b4aa000), (6959, 0xb22df26900), (6963, 0x174c8148), (6964, 0x31d9b8), (7019, 0x16bc87996600), (7021, 0x18cb009c700), (7022, 0xbfae28f00), (7079, 0xa40d903a7400), (7080, 0x8b4646b0a00), (7141, 0x7294283a00), (7142, 0xb01fe400), (7143, 0x34bc0), (7199, 0xfa98c2933400), (7200, 0x37291b34500), (7261, 0xa6dad800), (7319, 0xcdb7908f000), (7320, 0xb67f5c400), (10559, 0x538589a1380), (10561, 0x3324e46540)]) (BlockTree.leaf 21603 [(0, 0x5608d760), (57, 0x525c92628900), (58, 0x222164cde40), (119, 0x9c6d2a800), (120, 0x43fa580), (177, 0x47f3364c6000), (178, 0xa4770ae800), (239, 0x9450c00), (297, 0x280e9f1b000), (298, 0x1a1231c00), (3597, 0xfa909ce3a80), (3598, 0x251ee7d5e0), (3717, 0x7bbc5a1e400), (3718, 0xaffacfd00), (3837, 0x30e21d4800), (3838, 0x172c9e00)])))
def telim2_Up : BlockTree := (BlockTree.leaf 5 [(0, 0x6b4), (2, 0x822), (119, 0x34bc0), (179, 0xee5c0), (180, 0x378c0), (181, 0x1d88), (299, 0x3f480), (3597, 0x11160), (3600, 0xddb8), (3602, 0x14a), (3657, 0x3564c0), (3717, 0x359db40), (3719, 0x86ef20), (3720, 0xba540), (3721, 0x102c), (3777, 0xf23fa00), (3778, 0x1dc9640), (3839, 0xd2f00), (3897, 0x14db5b00), (3898, 0x58fd40), (7197, 0x300de0), (7257, 0x63720c0), (7259, 0x8516a0), (7260, 0x448e0), (7317, 0x2eff5900), (7318, 0x30e1de0), (7379, 0x5eec0), (7437, 0x20acfd80), (7438, 0x4a2860), (10797, 0x2d0d020), (10799, 0x1da9c0), (10800, 0x26ac), (10857, 0x2dad3040), (10858, 0x15b8d70), (10919, 0xa8c0), (10977, 0xed4e000), (10978, 0x13c680), (14397, 0xe1410a0), (14398, 0x215ef8), (14517, 0x215ef80), (14518, 0x1a5e0), (216001, 0x384), (216002, 0x48), (216120, 0x32a0), (219660, 0x10e0)])
def telim2_Un : BlockTree := (BlockTree.leaf 4 [(0, 0x870), (2, 0x4e0), (4, 0xc), (60, 0x6e40), (61, 0x2910), (62, 0x354c), (63, 0x2f4), (121, 0x24ca8), (122, 0xec4), (123, 0x120), (240, 0x107ac0), (241, 0x11ee0), (3599, 0xbdd8), (3600, 0x21db0), (3602, 0x2724), (3659, 0x17d450), (3660, 0x12cf00), (3661, 0xc5aa8), (3662, 0x459c), (3719, 0xa17fc0), (3780, 0x5c4900), (3781, 0x1cd40), (3838, 0x21829080), (3839, 0x172c9e0), (3958, 0x42bdf00), (7199, 0x161958), (7200, 0x1658a0), (7201, 0x62e08), (7202, 0x8dc), (7259, 0x14e3440), (7320, 0x3df680), (7321, 0x6978), (7378, 0x4952cd00), (7379, 0x1d0b8c0), (7498, 0x42bdf00), (10799, 0xa267c8), (10860, 0x98ee0), (10918, 0x30dfe3c0), (10919, 0x9e3400), (11038, 0x163f500), (14458, 0x962b5c0), (14459, 0xed4e0), (14578, 0x278d00), (216001, 0x510), (216061, 0x5460), (216062, 0x438), (219601, 0x4bf0), (219602, 0xb4)])
def telim2_Wp : BlockTree := (BlockTree.leaf 6 [(0, 0x1)])
def telim2_Wn : BlockTree := (BlockTree.leaf 0 [])
def telim2_Gp : BlockTree := (BlockTree.leaf 0 [])
def telim2_Gn : BlockTree := (BlockTree.leaf 2 [(0, 0x1)])
lemma telim2_cert : checkComb2Tree (2 ^ 72) 4 60
    [8, 6, 4, 1] [4, 4, 3, 1] [6, 0, 0, 0] [6, 7, 5, 2] [2, 0, 0, 0] [10, 10, 7, 0]
    telim2_Up telim2_Un sg0_tp sg0_tn
    telim2_Wp telim2_Wn sg5_tp sg5_tn
    telim2_Gp telim2_Gn treeS2_p treeS2_n = true := by
  decide +kernel

lemma telim2_G_ne {F : Type*} [Field F] [CharZero F] {B d f t : F} (hf : f ≠ 0) :
    evalRadixTree 4 60 ![f, d, B, t] telim2_Gp - evalRadixTree 4 60 ![f, d, B, t] telim2_Gn ≠ 0 := by
  have heq : evalRadixTree 4 60 ![f, d, B, t] telim2_Gp - evalRadixTree 4 60 ![f, d, B, t] telim2_Gn =
      (-1 : F) * f ^ 2 := by
    simp only [telim2_Gp, telim2_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_castSucc, Fin.isValue, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hf)

def treeS3_p : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 6 [(0, 0x107ac0), (1, 0x76a70), (3, 0x16aeb0), (4, 0xe8c2c), (5, 0x1e028), (7, 0x10d2e), (8, 0x2bd9), (60, 0x60ae00), (61, 0xc1cc80), (64, 0x5340a8), (65, 0xa70940), (68, 0x15ae), (122, 0x69fd3e0), (125, 0x3a42290), (126, 0xf50898), (127, 0x21d68), (182, 0xfefc5e0), (183, 0x4b2c22c0), (240, 0x31ebd8a00), (243, 0x972079b0), (244, 0x6a9839f0), (245, 0xab596b8), (246, 0x1cc1b8), (300, 0xde49aa00), (301, 0xbae415f00), (306, 0x7e90), (361, 0xb729ec500), (362, 0x62bf21080), (363, 0xf3c9f240), (364, 0x110387a0), (480, 0xad43954c00), (481, 0x289065c300), (482, 0x15a74a080), (483, 0x490b9c0), (600, 0x27d4af9000), (601, 0x1a1231c00), (3600, 0x13f692f0), (3603, 0xe03d7f8), (3604, 0x4df97fc), (3605, 0x268ffa4), (3608, 0x10fe), (3660, 0x1f375fc20), (3665, 0x1f00b6c0), (3666, 0x3fd6ad0), (3667, 0x2a42c), (3720, 0x1003dcd120), (3721, 0x2952197a0), (3723, 0x9182b1d0)]) (BlockTree.node (BlockTree.leaf 3733 [(0, 0x1518), (51, 0x6846ec6400), (54, 0x176c11b4200), (57, 0x2547d7250), (58, 0x2d3fd1d0), (59, 0x1ca598), (111, 0x5a5860ac400), (112, 0x1ce3c89e200), (114, 0x3d27689bc40), (115, 0x17f5265f220), (116, 0x1b245f3400), (172, 0x16f27c668c00), (177, 0x20fc1780), (232, 0xace3fd40400), (233, 0x1ed7b425e400), (234, 0x8311cd64480), (235, 0xf5ecb1b240), (236, 0x3584a3480), (237, 0xed4e0), (296, 0x163f500), (351, 0x2e76b9060c800), (352, 0xbd640bc77400), (413, 0x48a104ed600), (414, 0x1925d10e00), (471, 0x213d5a75ef000), (472, 0x1f81bcdf6800), (591, 0xdbf983c4000), (3469, 0xcaba8900), (3470, 0x1e68c7c0), (3472, 0x235f36920), (3473, 0x48af86270), (3475, 0x1b299670), (3476, 0x18bb89ea0), (3477, 0x7ff5edfc), (3478, 0x21b7c624), (3479, 0x1764de0), (3529, 0x3f243b3400), (3530, 0xbe0ee0700), (3532, 0xa00bd61040), (3533, 0x5384e3f620), (3589, 0x76ad2424c00), (3590, 0x1e7d0d9a800), (3592, 0x1083376d34c0), (3593, 0x142f39be880), (3594, 0xb7a163f160), (3597, 0x41b9dfe80), (3598, 0x1a275ed8), (3599, 0x23dc)]) (BlockTree.leaf 7382 [(0, 0x5ed3ef590c00), (1, 0x28a4cd3eea00), (3, 0xb5ef16ed5600), (5, 0x2ab3dde31140), (6, 0x78f882eb7a0), (7, 0x456af208a0), (60, 0xd2415b57fc00), (61, 0x1cc68a0510500), (63, 0x22a6f91962d00), (68, 0x18274530), (121, 0x921cdbe5a5800), (124, 0x2e8bc6aad400), (125, 0x2a534360d680), (126, 0x2ea84239800), (127, 0x3f42eebc0), (128, 0xed4e0), (181, 0x1631dd3a64000), (182, 0x210bdde00d0800), (183, 0x6277cdaedf600), (184, 0x8117a2d5ee00), (187, 0x30f1b00), (240, 0x4f45bb7a6b6000), (242, 0x2cac51ea81000), (300, 0x3abb4d48f353000), (301, 0xb3d8de9fa5f400), (304, 0x1f7ad00a3100), (305, 0x2dec50b300), (362, 0x1d2ab04fc61000), (363, 0xa9470265d400), (420, 0x6265ad5bb54c000), (421, 0x4a6f4e36328000), (482, 0x119d7b0d32000), (540, 0x9d161e68674000), (541, 0x1d00251f17000), (3420, 0x6074599500), (3421, 0xe411da200), (3423, 0x8dd6f44c00), (3424, 0x60e22cd920), (3427, 0x176ea06a0), (3430, 0x20904), (3480, 0x19ed406aa800), (3481, 0x4a0b2109800), (3483, 0x1d24a92a3600), (3484, 0x33da8d51040), (3488, 0x1463be858), (3489, 0x27810c0), (3540, 0x286c8b107aa00), (3541, 0x96dac0a47400)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 10925 [(0, 0x1ebb183462e00), (2, 0x4991940fe820), (3, 0x90530cf79f0), (4, 0x350af51600), (57, 0x184c32375c3000), (58, 0x93678de17e800), (60, 0x91cd3f9e73400), (65, 0x3b4b970), (118, 0x3fede2d5a01000), (122, 0x271574b1d540), (123, 0x240f0001620), (124, 0x151de97a0), (178, 0x4a86d4a116c000), (179, 0xd874936c63400), (180, 0xaf6c082b8a800), (181, 0x2141112f8dc00), (184, 0x215ef80), (239, 0xca4412844e0c00), (240, 0x2e393618ab800), (295, 0x2cdd897ea0e30000), (297, 0x3d4d666207528000), (298, 0x439246e6bb14000), (301, 0x2c5dc0f40c00), (302, 0x17f3ea8200), (355, 0x17d62518127c46000), (359, 0x7feaeeffeea800), (360, 0x153826f5e1000), (417, 0x3ef1c0c492558000), (418, 0x1391944ec198000), (475, 0x4cd18404b42354000), (479, 0x23f2460832000), (537, 0x4becd2f6ba70000), (538, 0x4d55b852e8000), (595, 0x125ccf81277828000), (715, 0x5190686770b0000), (3477, 0x11855f172000), (3478, 0x29c2c4d09c0), (3480, 0xc5f4e243c40), (3481, 0x26c188270e0), (3485, 0x1c04e7ac), (3537, 0x3c2c4f192d200), (3538, 0xacd7e77bdb00), (3540, 0x1af5fc16cf580), (3542, 0x2aaaf3354ee0), (3543, 0x37fefb0cdf0), (3544, 0xb7be3ea50), (3597, 0x42dec5b45de800), (3598, 0x10487a1ae20300)]) (BlockTree.leaf 14525 [(0, 0xda76eea127d80), (5, 0x105090), (57, 0x1111a71fbafd400), (58, 0xa113cc49649400), (62, 0xa0600f4ba40), (63, 0xa22d42d2c0), (64, 0x21f14e80), (118, 0x17aecf619d30e00), (121, 0x23bb244898d00), (179, 0x24e6ade1a289c00), (180, 0xaa38a8b49f200), (235, 0x12f6cd5eeb4f8000), (237, 0xe68a16cb14c32000), (238, 0x97d59210f8ee800), (241, 0x176bee187600), (242, 0x3cb00a900), (295, 0xa91e91a628aa78000), (299, 0xb9a9658dbf8000), (300, 0x1043904fc4800), (357, 0xa8835b6361b30000), (358, 0x1e5f1b064105c00), (415, 0x16ecc426637bf9c000), (419, 0x1c9a4e0cc1000), (477, 0x9236107cbea0000), (478, 0x508ea00107000), (535, 0x3ffbe1e6a7eeb0000), (655, 0xbe50f39c06f0000), (3477, 0x197dd2ce45a00), (3478, 0x3ea42738ea00), (3480, 0x79f9f4326140), (3482, 0x7e6d9b21840), (3483, 0x5b5f6e8d58), (3484, 0x4af6c7d8), (3537, 0x3ed52efa103a00), (3538, 0xc124ce44d1800), (3540, 0x875e0d8795680), (3541, 0xebb2231e020), (3597, 0x2438aab92d19800), (3598, 0xbc7305b3254c00), (3602, 0xce11f1c40), (3603, 0xf9d63f860), (3658, 0x2f6e7e83df87800), (3661, 0xef6899e71700), (3662, 0x97b81a680), (3719, 0x287839ec93bb800), (3720, 0x8bbf9a8c4b600), (3722, 0x24ef1bd00), (3777, 0x184bc2430611d9000)])) (BlockTree.node (BlockTree.leaf 18303 [(0, 0xa6758100a4cc000), (3, 0x51dd6032200), (57, 0x1e20899bdab043a000), (61, 0x77b254c0559800), (62, 0x583810d7f000), (119, 0xcda328ab6189c000), (120, 0x16df400ad0ee000), (177, 0x2d0aa5e196f1892000), (181, 0xb00e5d755000), (239, 0x8034c3b641da000), (240, 0x2af6bbbc48000), (297, 0x5b1705ee42fcb4000), (417, 0xbe50f39c06f0000), (3299, 0x1388db9094f900), (3300, 0x3362a82caff40), (3302, 0x1d7677a210ba0), (3303, 0x58cff92630), (3304, 0x77d7222f50), (3359, 0x1b525b4adeba800), (3360, 0x6832b893813d00), (3362, 0x2f0f38d2ee040), (3365, 0x2f28e040), (3420, 0x2ddab44b6ecaa00), (3423, 0x289a01045600), (3481, 0x147b412de228600), (3482, 0x29d24ca73ee00), (3484, 0xd0918e00), (3539, 0x15b7da8d97f200400), (3540, 0x5e958468801d900), (3543, 0x670b4a2500), (3597, 0x2d403a8ef1d8716000), (3601, 0x2565cc8f683800), (3602, 0xcb2bc9b3400), (3603, 0x4585da00), (3659, 0x84e9819d743be000), (3660, 0x902b2dd4337800), (3717, 0x2f0fb2003f00480000), (3721, 0x20f8826a9000), (3779, 0x3c7bad49c75c000), (3780, 0xc87f6c195000), (3837, 0x44fae0bd946744000), (3957, 0x69bb32015930000), (6899, 0x712b90dc52c100), (6900, 0x1605b5ca024400), (6902, 0xd98116692c80), (6959, 0xe875298d345c00), (6960, 0x15691b67f3fb000), (6963, 0x253d2d51100)]) (BlockTree.leaf 25324 [(0, 0x4a93cbcd748c00), (1, 0x4072199a6c00), (58, 0xaa4cf0dcedde5000), (59, 0x1a78773760a9000), (62, 0x202781a00), (116, 0x26e560815585b33800), (120, 0x55d37f5901c00), (121, 0x87c96dc800), (178, 0x2eec212cf882d000), (179, 0x1ca16f065b8000), (236, 0x1c29dcbccd779e1000), (240, 0x26b301d9000), (298, 0xff3f2b54cbc000), (299, 0x1e8d524d0000), (356, 0x1e392d3484ce30000), (476, 0x233e66007310000), (3478, 0x87cde108634e00), (3479, 0x3df00f48265f40), (3540, 0x5e5f67bb92500), (3598, 0x2afaff041bae5800), (3599, 0x2de13aba2f6300), (3656, 0x13294076d8139bd000), (3660, 0x42dd49b7fc00), (3718, 0x889113f1d010000), (3719, 0x24402e66dcc00), (3776, 0x9a415d296903e5000), (3838, 0x239081cda20000), (3839, 0x1e8d524d000), (3896, 0x7b632a94b3d38000), (4016, 0x70c7acce3d0000), (7138, 0x4533b8949002200), (7196, 0x4ff9dc9f0d1a52c00), (7258, 0xa01b779ba45000), (7316, 0x1c048add084575000), (7378, 0x20b342166a000), (7436, 0x1110f89c57934000), (7556, 0xc87f6c1950000), (10736, 0x877d216dd3f05c00), (10856, 0x21743ad26d383000), (10976, 0xfdc144d0094000), (11096, 0x98c29b810000)]))))
def treeS3_n : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 8 [(0, 0x48fa8), (4, 0x4f966), (7, 0xc8), (60, 0x1d0b80), (61, 0x16b8280), (64, 0x319890), (65, 0x8979c), (118, 0xf858900), (119, 0xd90080), (121, 0x4247b50), (122, 0xad7d818), (126, 0x1c2), (178, 0x6dda300), (179, 0x65e3bd80), (182, 0x1ede1d40), (183, 0xe988150), (184, 0x977958), (185, 0x6978), (239, 0x17879580), (240, 0x13e406980), (300, 0x2a1124640), (301, 0x1789b5b80), (302, 0x4e6ef160), (303, 0x225b910), (358, 0x37c35c3000), (363, 0x9c9f0), (418, 0x2a4ce15c00), (419, 0x306e3e3200), (420, 0x44ff21b80), (421, 0x3c9fba00), (422, 0x13c680), (538, 0x8371102800), (539, 0xd94249400), (540, 0x2a7c7700), (658, 0x4585da000), (3596, 0x641ce80), (3597, 0x1e08ac0), (3599, 0x16784400), (3600, 0x16e3d8), (3604, 0xe3b43a), (3605, 0x121614), (3656, 0x10bcd5300), (3657, 0x76622e80), (3659, 0x26665f140), (3660, 0x11ae7ab60), (3661, 0x5b2a3e0), (3662, 0x531b2f8), (3716, 0x9afa14b00)]) (BlockTree.node (BlockTree.leaf 3725 [(0, 0x9f29f4d80), (3, 0x18444edb10), (5, 0x128cc6dd8), (6, 0x595b4c68), (7, 0x19d2794), (60, 0x3f9b166900), (61, 0x5d322f500), (63, 0x4abcc95c00), (64, 0xd84bd4160), (121, 0x60f44b2a800), (125, 0x1253a3ab0), (126, 0x4d08e60), (179, 0xbebd610b800), (181, 0xf3d4938aa00), (182, 0xaffbdf7a180), (183, 0x1e97a87ec80), (184, 0x11218bf240), (186, 0x8e620), (239, 0xaeb1b53b9000), (299, 0x15908ca69000), (300, 0x8a86f53a2800), (301, 0xa38fe10cc00), (302, 0x1e937671c00), (303, 0x2a5134c800), (361, 0x66aaae8bf00), (362, 0x33109d5b00), (363, 0x55beaf00), (419, 0x3c79bc4ef3000), (420, 0x702a06c96800), (481, 0xbda6210200), (539, 0x897bf25a8000), (540, 0x36fe60f1000), (3479, 0x48f911e80), (3482, 0x7648d1d80), (3488, 0x8e08), (3539, 0xddb0828500), (3542, 0x9f104489a0), (3543, 0x32cc08edb0), (3544, 0x410952150), (3545, 0x2fc1e3148), (3546, 0x51caa520), (3547, 0x4f2a2c), (3599, 0xfca42d09a00), (3603, 0x240f21ec190), (3604, 0x27dce8c8e0), (3659, 0x9ab000135600), (3661, 0x7bbab0f2800), (3665, 0x14ac5ba70)]) (BlockTree.leaf 7391 [(0, 0x16e2ca0), (53, 0x4523cc6cb4400), (55, 0x6e13ff2f7c00), (56, 0x49cd03bef540), (57, 0x7a5581651c0), (58, 0x20c0f1fa50), (111, 0x176cbc6b4b1800), (113, 0x1037e2222c0000), (114, 0x7602553886a00), (171, 0x9e49ee38c8a000), (176, 0x76b91726380), (177, 0x55d8c131c0), (232, 0x5b52096f877000), (234, 0xd899e9140800), (235, 0x746e141a1c00), (236, 0xb26590b100), (237, 0x5f03bb00), (293, 0x257567f3b06800), (294, 0x14912f7043e00), (351, 0x74cbf1282c88000), (352, 0x9ec3c1bdc21000), (355, 0x218e6b08a00), (413, 0x9414f7b39c000), (414, 0x18eb43ed3400), (471, 0x2b5464f96274000), (472, 0x122017336e6000), (591, 0xe80128f8b8000), (3409, 0x88d782e00), (3413, 0xff51382b00), (3416, 0x9322dbcbc0), (3417, 0x11d0581880), (3419, 0x9c51b610), (3420, 0xb9167ec), (3469, 0x3e5ce1a4c00), (3473, 0x28b8affccc00), (3476, 0x3fc155a37e0), (3477, 0x32654ac50d0), (3478, 0x2d53b191f0), (3529, 0xc08b92464400), (3533, 0x24a4edbb17d00), (3535, 0xa15019d6b40), (3539, 0x549cba18), (3540, 0x4cba8), (3589, 0x143b941881a000), (3593, 0xf5dbc23656c00), (3595, 0x6eb389db1e00), (3596, 0x5ee3b3f00a00), (3597, 0x7a04aa13f00)]))) (BlockTree.node (BlockTree.node (BlockTree.leaf 10989 [(0, 0x10bee433a0), (51, 0x13aa5f3c989c800), (53, 0x5ba0827ff9800), (55, 0x370f7fffc55600), (56, 0x1500016f7eec00), (57, 0x1210383a27800), (111, 0xa8d5ccbc43e1000), (113, 0x5150e292b920000), (118, 0x39487c3ef00), (119, 0x32115993c0), (171, 0x26236e8cea607000), (173, 0xb0a4d5dfba67000), (174, 0x2a7e1196d606000), (177, 0x104db4fd86000), (178, 0xba5a95be00), (179, 0x30aa7f00), (235, 0x101003bb8b86000), (236, 0x4579c43b9b000), (293, 0x58e16e628f533000), (294, 0x320f62d7f67e000), (297, 0x1e592de9800), (351, 0x41f383f98a83e4000), (355, 0x1c5ac838097000), (356, 0x201463374000), (413, 0x180bef22c54a6000), (414, 0x3e076bd7d4c000), (471, 0x3165748fd477a0000), (533, 0x60ab2667a20000), (591, 0x3b794c20c22b0000), (3411, 0x382064ade00), (3415, 0x182511732780), (3418, 0x2c74debd2c0), (3419, 0x12651d79628), (3420, 0xcf0af6818), (3422, 0x2ab70), (3471, 0x15e02e59fdc00), (3475, 0x2bcb232070a00), (3477, 0xbf431dced40), (3481, 0x5e3dfa0), (3531, 0x37f7db819b5000), (3535, 0x17237d5ad80600), (3537, 0x723cbaafc80), (3538, 0x2753b1446b60), (3539, 0x2a00e80be10), (3540, 0x29168fa90), (3591, 0x4a3c182958fd000), (3595, 0x494f1d63529400), (3596, 0x11ecfa58e98800)]) (BlockTree.leaf 14586 [(0, 0x21039d0764f00), (54, 0x3411b83b6bbc0800), (56, 0xc384f1ac4ba0000), (58, 0xb7fa9f09fc3e00), (59, 0x185cd5f08e900), (61, 0x25be84bc80), (62, 0xb046d2cc0), (114, 0x101e0d5414845f000), (116, 0x418a09e319088000), (117, 0x755252c02b36000), (120, 0xc30b716faa00), (121, 0x2dd2d2d200), (122, 0xb964f00), (178, 0x1f5ce79043e6000), (179, 0x56066689cf200), (236, 0x11619fc5d84ce4000), (237, 0x5dbf75e4839b000), (240, 0xa7d5204400), (294, 0x171666cc46859ca000), (298, 0x1e95fa5784c000), (299, 0x10bd6eb1a800), (356, 0x36f63e0e68582000), (357, 0x4ee0fcabac3000), (414, 0xca80ba51dccdd0000), (476, 0x99dd36ba484000), (534, 0xac795cc566498000), (3414, 0x9ddb1b290600), (3418, 0x10d6c2d487900), (3420, 0x38e4be8a210), (3474, 0x331c7faed69c00), (3478, 0x10acc7bf747400), (3481, 0x38dd98f9de0), (3482, 0x4b9626f250), (3483, 0xa02e400), (3534, 0x67b350d285a8c00), (3538, 0x2ff26a9d5c2e00), (3539, 0x251e6ca64e880), (3540, 0x12f4fb8c72760), (3543, 0x8e620), (3594, 0x6492fe2d6e08c000), (3596, 0xbc1500ce13f1000), (3598, 0x14a0a38dcdc7c00), (3599, 0xa58fd91b47700), (3602, 0xd1ff6640), (3654, 0x2ad4b59912cbc4000), (3656, 0x8fb6c274f012e800), (3657, 0x9e0cd6a25074800), (3660, 0x3c48ded43100)])) (BlockTree.node (BlockTree.leaf 18300 [(0, 0x29bffb87a3708e000), (4, 0x1a1d46337ca5000), (5, 0x2a9f8ee5ee000), (62, 0x18d4793a38be77000), (63, 0x5514b2c9a259000), (66, 0x12bd13c200), (120, 0x354df26765c7140000), (124, 0xf4fb2f53f5000), (125, 0x3f24107d000), (182, 0x3904be2fd0874000), (183, 0x31ad4911b34000), (240, 0x153e70aa3a2805c000), (302, 0x721f62ac1f4000), (360, 0xce2d07e907840000), (3300, 0xf6a65a7019600), (3304, 0x49e4b8b28b800), (3308, 0x154bd3f80), (3360, 0x3f96e350e68ac00), (3364, 0x1094c5a7da9a00), (3366, 0x42dec3492660), (3367, 0x24c3a827c0), (3420, 0x5f4935cef4524800), (3422, 0x3a01de724351c00), (3424, 0xe35cb957a42800), (3425, 0x5581b6a5d1640), (3427, 0x16a1924c0), (3480, 0x3a1fdce4e31663000), (3482, 0x9dcf36276fafac00), (3483, 0x6eed6f6982ba600), (3486, 0x7820912a600), (3540, 0x7ea9d916832887000), (3544, 0xa4ec6a77d3b800), (3545, 0x8c9a5f8e1800), (3602, 0x12d877a4c691f2800), (3603, 0x27ebf46aea40800), (3660, 0x41ac1735076f784000), (3664, 0x3c729b5558800), (3665, 0x599e8b0400), (3722, 0x1f66cf91bee2e000), (3723, 0x10b549021c0000), (3780, 0x12e6d0258dcc566000), (3842, 0x2e8b4b614e0000), (3900, 0x8543f1b1b3148000), (6900, 0xe73bf4c917ca00), (6904, 0x2a164a5a3d380), (6906, 0x524d02b9a40), (6960, 0x2c5c2b2e93e5a400), (6964, 0x44437bc9ba6900)]) (BlockTree.leaf 25265 [(0, 0xc1564ccf4400), (55, 0x2adbd94f7056fdc00), (57, 0x5cf5ba9748947e00), (58, 0x2692b15fda17800), (61, 0x4c6bbb6e00), (115, 0xa56d7b59fcd9aa000), (119, 0x1daf060a2d1400), (120, 0x98c29b81000), (177, 0x7d0faae7f852e000), (178, 0x94c31d3bec8000), (235, 0x2e81e494486549d000), (239, 0x6b5064481000), (297, 0x986c64b65b84000), (298, 0x2e25744ef8000), (355, 0x9a391611546b90000), (417, 0xaccf598388000), (475, 0x32a9b2a0a5670000), (3535, 0x8211b9b11d61a00), (3539, 0x6fa6f5514bc00), (3595, 0x105f1eb4bccf2d400), (3597, 0x1c1bfdfb0c690e00), (3598, 0x529569b5887f00), (3655, 0x7067cfe1c0e5c0000), (3659, 0x1dd53ed6bce00), (3717, 0x1a973a7b32f8f400), (3718, 0xd98116692c800), (3775, 0x12dd005d3ddd3aa800), (3779, 0x380316e2800), (3837, 0x18188d3ffc24000), (3838, 0x338e7ae1f000), (3895, 0x2d438e3c35e8c4000), (3957, 0x157b5dde24000), (4015, 0xb617b9acfd28000), (7135, 0x28a58a07592e8200), (7137, 0x370e467905aa000), (7195, 0x26f3f99c6021e7400), (7257, 0x241bee3875e3400), (7315, 0x40ad82ca065b90000), (7377, 0x18d6a488d9a000), (7435, 0x71dbfc68cfe24000), (7497, 0x11d270024000), (7555, 0x16739a1ad5a0000), (10735, 0x5719957d75f5f200), (10855, 0x5a536b9e8d4ae800), (10975, 0x76f298418456000), (11095, 0x12cbf2225f8000)]))))
def telim3_Up : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 9 [(0, 0xc990), (3, 0x21be2), (4, 0x1914), (60, 0x11d438), (61, 0xc5670), (118, 0x123c0c0), (120, 0x1e45d8), (121, 0x773670), (122, 0x3eb674), (123, 0x265d4), (178, 0x309d500), (179, 0x4248de0), (239, 0xde9e0a0), (241, 0x1766a0), (242, 0x6108), (300, 0x17372a0), (301, 0x448e0), (358, 0x80b1cd00), (359, 0x10f4b2c0), (478, 0x9450c00), (3596, 0x6ac980), (3597, 0x2ab70), (3599, 0x2661ff0), (3656, 0x135aec00), (3657, 0x1b5d3c0), (3659, 0x4e908a00), (3661, 0x2be7740), (3662, 0x8bdb20), (3663, 0x10fe0), (3716, 0xf7805a00), (3717, 0x430191c0), (3719, 0x248b2d500), (3720, 0x33ded860), (3777, 0x3b8374900), (3837, 0xdf9d4e700), (3838, 0x1336548780), (3839, 0x221872080), (3840, 0x17ee1620), (3841, 0x66d50), (3956, 0x1b0b5162800), (3957, 0x30b43ab300), (4018, 0x1886afc00), (4076, 0x92a657d800), (4077, 0x32d6add00), (7196, 0x256acdc0), (7197, 0x4112ca0), (7199, 0x446c8bf0), (7201, 0xbc4e40)]) (BlockTree.leaf 7211 [(0, 0x1afce8), (54, 0x55ee25000), (55, 0xf7fcefc0), (57, 0x44fa1da30), (58, 0x447532c8), (114, 0x2c4f124500), (115, 0x125792e500), (175, 0x5eefb53800), (176, 0x85f287000), (177, 0x12cf5e920), (178, 0x117888c0), (236, 0x1e89b0db80), (237, 0x5de00b20), (294, 0x14fa34cbf000), (295, 0xbfe905c900), (352, 0x138eaa05f1800), (356, 0x2096be300), (414, 0x511092b1000), (415, 0x6d7f9dc00), (472, 0x119450a7b4800), (592, 0xa4fb22d3000), (3594, 0x42b743680), (3595, 0xa8f0c780), (3597, 0x1e9f65be0), (3598, 0x1270b2e8), (3599, 0xd9878), (3654, 0x5c7a339b00), (3655, 0x185b285140), (3715, 0xc91b6a0740), (3718, 0x35eddc0), (3776, 0x28edddfc00), (3777, 0x2f8bc0c0), (3834, 0x2fe798c33200), (3835, 0xe442a83780), (3892, 0x549ceb4503800), (3896, 0xd5f9d500), (3954, 0x78d9abf2000), (3955, 0x4b9b29e00), (4012, 0x31b1de4472000), (4132, 0x112f7e4b5000), (7194, 0x2d50958300), (7195, 0x99fb75d60), (7197, 0x42b2d058), (7254, 0xac69480b00), (7255, 0xa6ff57df40), (7258, 0x2495a0), (7316, 0xe64e79240), (7317, 0x3c40ce0)])) (BlockTree.node (BlockTree.leaf 14585 [(0, 0x2b0408cf8000), (1, 0x6665350e00), (58, 0x8b4d41146bc00), (62, 0x1bcf2400), (120, 0x44daf0f2c00), (121, 0x156fabc00), (178, 0x3479bb0eda800), (298, 0xb74fedce000), (3420, 0x69967cb000), (3421, 0x2f6e9a0310), (3482, 0x149449a40), (3540, 0x10ada076b200), (3541, 0xf46a92680), (3598, 0x6ccee739fd000), (3660, 0x11105a57000), (3661, 0x22c2ed00), (3718, 0x19db44c085800), (3838, 0x3d1aa49a000), (7080, 0x246eed06100), (7138, 0x27ff222147300), (7200, 0x18cdc11c00), (7258, 0x605dc063f000), (7378, 0xa2f1b6f000), (10678, 0x57006f5d4500), (10798, 0x897bf25a800), (10918, 0xadcea1000), (201424, 0x5898), (201425, 0x7080), (201484, 0x1e960), (201485, 0x87000), (201486, 0xf078), (201543, 0x62e080), (201546, 0x2e68), (201603, 0x1beec80), (201604, 0x5cf1c0), (201723, 0x76a700), (205021, 0x200940), (205025, 0x49d40), (205081, 0x641ce80), (205085, 0x74040), (205141, 0x6487b180), (205143, 0x1a90c1c0), (205144, 0x114db00), (205201, 0x1c6374c00), (205263, 0x5b76100), (205321, 0x271b4aa00), (208621, 0x5a1a040), (208625, 0x1d010)]) (BlockTree.leaf 223266 [(0, 0xba75d680), (2, 0x242cd0c0), (3, 0x71b560), (60, 0x581ec6e00), (122, 0x379e480), (180, 0x3d445b500), (3540, 0x547863c0), (3542, 0xcdc9a40), (3600, 0x55a4ba780), (3662, 0x8a6d80), (3720, 0x1bcf24000), (7140, 0x1a659f2c0), (7260, 0x3e921100), (208863, 0x5eec0), (212403, 0x1fa40)])))
def telim3_Un : BlockTree := (BlockTree.node (BlockTree.node (BlockTree.leaf 7 [(0, 0x1a5e0), (1, 0x1518), (3, 0x305e8), (4, 0x16698), (60, 0xf99c0), (61, 0xa7850), (64, 0x204504), (65, 0x563c4), (66, 0xe10), (121, 0x6c1290), (182, 0xbb7e20), (183, 0x8162d0), (184, 0x1a0f40), (240, 0x2203c380), (242, 0x13ab140), (300, 0x43349700), (301, 0x1da7c5c0), (362, 0x5168a0), (420, 0x3dcc5000), (421, 0x3033d80), (3600, 0x19eb0a0), (3602, 0xb92878), (3603, 0x8f316c), (3604, 0x4feda4), (3605, 0x41424), (3660, 0x333dfbc0), (3662, 0x923b8c0), (3720, 0x2a42f3900), (3723, 0x18aaf10), (3724, 0x229b60), (3778, 0x13901e200), (3780, 0xef6e27200), (3781, 0x4557ff540), (3782, 0x43636440), (3783, 0x98ee0), (3838, 0x48ac511400), (3898, 0x6a731b3400), (3899, 0x30a29de900), (3900, 0x124c4bb00), (3901, 0xe71ff80), (3902, 0xa61d00), (3960, 0x538624200), (3961, 0x1e342d80), (4018, 0x18ba0e62800), (4019, 0x1487ed9400), (4138, 0x138da55000), (7196, 0x6c1f380), (7200, 0x3dd53620)]) (BlockTree.leaf 7209 [(0, 0xad43c30), (54, 0x233229900), (58, 0x550b58740), (61, 0x25fc38), (62, 0x54e70), (114, 0x48014a5d00), (118, 0x22a32df940), (119, 0x544088d30), (120, 0x4b5e99f8), (121, 0xbc868), (174, 0x46e17742000), (176, 0xf5385c0c00), (234, 0x1f4aa9a31c00), (236, 0x99ff0d64400), (237, 0xf351011b80), (240, 0x404520), (294, 0x2a48ed1b4800), (298, 0x10d7308d00), (299, 0x1603fc80), (356, 0xfbd2cecec00), (357, 0x3deb362800), (414, 0x1bb01295c8000), (476, 0x9789c12c00), (534, 0x55ed77789000), (3594, 0x1fad25680), (3598, 0x2c7176460), (3654, 0x838b7b5700), (3658, 0x1b93cd3440), (3659, 0xead1e440), (3660, 0x13b45f60), (3714, 0xc7719630000), (3716, 0x672fe7ae00), (3718, 0x1a85584400), (3719, 0x63153c00), (3774, 0x7cf33fe2b800), (3776, 0x1bf774e66400), (3777, 0x17966fd0300), (3834, 0x13b3056552400), (3838, 0xb8b1b9180), (3839, 0x4181880), (3896, 0x1d5b6bc10000), (3897, 0x379e480000), (3954, 0x605dc063f0000), (4016, 0xacb8899800), (4074, 0xbfe7acf3a800), (7194, 0x3b64a62300), (7198, 0x79c16a1e0), (7200, 0x10854c0)])) (BlockTree.node (BlockTree.leaf 14463 [(0, 0xb7f42d3aa00), (4, 0x14942bfa40), (5, 0x1fc4a120), (60, 0xb53b97195e00), (62, 0x1f20e6697f00), (63, 0xe1f67e6480), (120, 0x2f7d443f0c000), (124, 0x28cbe0d00), (182, 0x1526b0a40600), (183, 0x137b1b3800), (240, 0x7edf3110ee800), (302, 0x4eeffa3000), (360, 0xa065f0144000), (3540, 0x37ae5bc0d00), (3544, 0x3196dfb20), (3600, 0x71aea5fefe00), (3602, 0xf2c04f54300), (3603, 0x2bfeb3f400), (3660, 0x33443d1244400), (3664, 0x21fd2c00), (3722, 0x678cc6a4a00), (3723, 0x25a880c00), (3780, 0x4e4fbcce00400), (3842, 0x104b5f1800), (3900, 0x40495d2cb000), (7140, 0x1a19bb026180), (7142, 0x2bd2b5400c0), (7200, 0x19bcedbecad00), (7262, 0xb4de392400), (7320, 0x167c00f7de000), (7382, 0x14470a400), (7440, 0xc8491b87000), (10740, 0x4e4d31072480), (10860, 0x26aadc297400), (10980, 0xf46a926800), (201545, 0xfd20), (201548, 0x1ba44), (201549, 0x168), (201605, 0xceb80), (201666, 0x4077c0), (201667, 0x34bc0), (201727, 0xa8c0), (201785, 0x1ee6280), (201786, 0x20a120), (205145, 0x34cce0), (205146, 0x8e620), (205148, 0x1518), (205205, 0xd04d00)]) (BlockTree.leaf 219669 [(0, 0x1216140), (61, 0xfd20), (119, 0x18b82000), (120, 0x375f00), (177, 0x3ed4cef00), (297, 0x7d242200), (3539, 0x15e0640), (3540, 0xd35978), (3659, 0x18690600), (3660, 0xed4e0), (3717, 0x897b40600), (3837, 0x7d242200), (7199, 0x54a9d40), (7257, 0x5ba3cb080), (7377, 0x29b6b600), (10797, 0x119914c80), (10917, 0x4a28600), (212340, 0x97e0), (212342, 0x870), (212400, 0x9e340), (215940, 0x8e620)])))
def telim3_Wp : BlockTree := (BlockTree.leaf 9 [(0, 0x1)])
def telim3_Wn : BlockTree := (BlockTree.leaf 0 [])
def telim3_Gp : BlockTree := (BlockTree.leaf 3 [(0, 0x1)])
def telim3_Gn : BlockTree := (BlockTree.leaf 0 [])
lemma telim3_cert : checkComb2Tree (2 ^ 96) 4 60
    [13, 10, 7, 2] [4, 4, 3, 1] [9, 0, 0, 0] [9, 10, 6, 3] [3, 0, 0, 0] [15, 14, 10, 0]
    telim3_Up telim3_Un sg0_tp sg0_tn
    telim3_Wp telim3_Wn sg76_tp sg76_tn
    telim3_Gp telim3_Gn treeS3_p treeS3_n = true := by
  decide +kernel

lemma telim3_G_ne {F : Type*} [Field F] [CharZero F] {B d f t : F} (hf : f ≠ 0) :
    evalRadixTree 4 60 ![f, d, B, t] telim3_Gp - evalRadixTree 4 60 ![f, d, B, t] telim3_Gn ≠ 0 := by
  have heq : evalRadixTree 4 60 ![f, d, B, t] telim3_Gp - evalRadixTree 4 60 ![f, d, B, t] telim3_Gn =
      (1 : F) * f ^ 3 := by
    simp only [telim3_Gp, telim3_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_castSucc, Fin.isValue, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hf)

theorem elim_to_treeS0_S3 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (hf : f ≠ 0)
    (h0 : cornerNum0 B d f g t x u = 0)
    (h1 : cornerNum1 B d f g t x u = 0)
    (h2 : cornerNum2 B d f g t x u = 0)
    (h3 : cornerNum3 B d f g t x u = 0)
    (h4 : cornerNum4 B d f g t x u = 0)
    (h5 : cornerNum5 B d f g t x u = 0)
    (h6 : cornerNum6 B d f g t x u = 0)
    (h7 : cornerNum7 B d f g t x u = 0) :
    (evalRadixTree 3 60 ![f, d, B] treeS0_p - evalRadixTree 3 60 ![f, d, B] treeS0_n = 0) ∧
    (evalRadixTree 3 60 ![f, d, B] treeS1_p - evalRadixTree 3 60 ![f, d, B] treeS1_n = 0) ∧
    (evalRadixTree 3 60 ![f, d, B] treeS2_p - evalRadixTree 3 60 ![f, d, B] treeS2_n = 0) ∧
    (evalRadixTree 3 60 ![f, d, B] treeS3_p - evalRadixTree 3 60 ![f, d, B] treeS3_n = 0) := by
  have hfg5 : evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5p - evalRadixTree 5 20 ![f, d, B, t, g] fgpiv_t5n = 0 := by
    rw [fgpiv_t5_eval]
    have h3' : (2 : F) * (-((60 : F) * B * d) + (270 : F) * B + -((180 : F) * d ^ 2) + (300 : F) * d + f * g + (18 : F)) = 0 := by
      unfold cornerNum3 at h3; linear_combination h3
    exact (mul_eq_zero.mp h3').resolve_left (by norm_num)
  have hin0 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg0_t5n = 0 := by
    rw [in_sg0_t5_eval]; exact h0
  have hin1 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg1_t5n = 0 := by
    rw [in_sg1_t5_eval]; exact h1
  have hin2 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg2_t5n = 0 := by
    rw [in_sg2_t5_eval]; exact h2
  have hin5 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg5_t5n = 0 := by
    rw [in_sg5_t5_eval]; exact c5_nx_eq_zero h4 h5
  have hin76 : evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5p - evalRadixTree 5 20 ![f, d, B, t, g] in_sg76_t5n = 0 := by
    rw [in_sg76_t5_eval]; exact c76_nx_eq_zero h4 h6 h7
  have h_sg0 := gel_sg0_step hf hfg5 hin0
  have h_sg1 := gel_sg1_step hf hfg5 hin1
  have h_sg2 := gel_sg2_step hf hfg5 hin2
  have h_sg5 := gel_sg5_step hf hfg5 hin5
  have h_sg76 := gel_sg76_step hf hfg5 hin76

  have ht_0 := comb2_tree_identity ![f, d, B, t] telim0_cert
  rw [h_sg0, h_sg1, mul_zero, mul_zero, add_zero] at ht_0
  have hS4_0 := (mul_eq_zero.mp ht_0.symm).resolve_left (telim0_G_ne hf)
  rw [evalRadixTree_drop4to3 (b₀ := 6) (b₁ := 6) (b₂ := 4) f d B t treeS0_p (by decide),
      evalRadixTree_drop4to3 (b₀ := 6) (b₁ := 6) (b₂ := 4) f d B t treeS0_n (by decide)] at hS4_0

  have ht_1 := comb2_tree_identity ![f, d, B, t] telim1_cert
  rw [h_sg0, h_sg2, mul_zero, mul_zero, add_zero] at ht_1
  have hS4_1 := (mul_eq_zero.mp ht_1.symm).resolve_left (telim1_G_ne hf)
  rw [evalRadixTree_drop4to3 (b₀ := 6) (b₁ := 6) (b₂ := 4) f d B t treeS1_p (by decide),
      evalRadixTree_drop4to3 (b₀ := 6) (b₁ := 6) (b₂ := 4) f d B t treeS1_n (by decide)] at hS4_1

  have ht_2 := comb2_tree_identity ![f, d, B, t] telim2_cert
  rw [h_sg0, h_sg5, mul_zero, mul_zero, add_zero] at ht_2
  have hS4_2 := (mul_eq_zero.mp ht_2.symm).resolve_left (telim2_G_ne hf)
  rw [evalRadixTree_drop4to3 (b₀ := 10) (b₁ := 10) (b₂ := 7) f d B t treeS2_p (by decide),
      evalRadixTree_drop4to3 (b₀ := 10) (b₁ := 10) (b₂ := 7) f d B t treeS2_n (by decide)] at hS4_2

  have ht_3 := comb2_tree_identity ![f, d, B, t] telim3_cert
  rw [h_sg0, h_sg76, mul_zero, mul_zero, add_zero] at ht_3
  have hS4_3 := (mul_eq_zero.mp ht_3.symm).resolve_left (telim3_G_ne hf)
  rw [evalRadixTree_drop4to3 (b₀ := 15) (b₁ := 14) (b₂ := 10) f d B t treeS3_p (by decide),
      evalRadixTree_drop4to3 (b₀ := 15) (b₁ := 14) (b₂ := 10) f d B t treeS3_n (by decide)] at hS4_3

  exact ⟨hS4_0, hS4_1, hS4_2, hS4_3⟩

def treeD9_p : BlockTree := (BlockTree.leaf 60 [(0, 0x2)])
def treeD9_n : BlockTree := (BlockTree.leaf 0 [(0, 0x9)])
def b3_cf0_Up : BlockTree := (BlockTree.leaf 2 [(0, 0x122ce8), (2, 0xc7b), (60, 0x40b00), (62, 0x3de), (120, 0xde30), (180, 0xe10), (240, 0x2a30), (3602, 0x32a), (3780, 0x4d58), (3838, 0x163f50), (7320, 0x1518), (7378, 0x9450c0), (10918, 0x5b7610), (14458, 0xed4e0)])
def b3_cf0_Un : BlockTree := (BlockTree.leaf 5 [(0, 0x78), (119, 0x3c), (3595, 0x4e2f84fd), (3597, 0xc151b), (3655, 0x1160633a), (3657, 0x27e16), (3715, 0x3e47944), (3717, 0x1a964), (3775, 0x10153c8), (3895, 0x2c7ea0), (7195, 0x71e8), (7197, 0x10cf2), (7255, 0xed4e0), (7257, 0x131dc), (7315, 0x72b280), (7435, 0x2c7ea0), (10795, 0x6ac98), (10797, 0x26ac), (10855, 0x6dc0e0), (10975, 0xed4e0), (14395, 0x215ef8), (14515, 0x1a5e0)])
def b3_cf0_Wp : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def b3_cf0_Wn : BlockTree := (BlockTree.leaf 0 [])
def b3_cf0_Gp : BlockTree := (BlockTree.leaf 0 [])
def b3_cf0_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def b3_cf0_Rp : BlockTree := (BlockTree.leaf 2 [(0, 0xa39374), (2, 0x6f6b), (4, 0x5), (3602, 0x1054), (7202, 0x42)])
def b3_cf0_Rn : BlockTree := (BlockTree.leaf 5 [(0, 0x370), (3595, 0x2bfab961d), (3597, 0x6cec5b), (3600, 0x28), (7197, 0xb7732)])
lemma b3_cf0_cert : checkComb2Tree (2 ^ 56) 3 60
    [5, 5, 4] [0, 1, 0] [0, 0, 0] [6, 6, 4] [0, 0, 0] [6, 0, 2]
    b3_cf0_Up b3_cf0_Un treeD9_p treeD9_n
    b3_cf0_Wp b3_cf0_Wn treeS0_p treeS0_n
    b3_cf0_Gp b3_cf0_Gn b3_cf0_Rp b3_cf0_Rn = true := by
  decide +kernel

lemma b3_cf0_G_ne {F : Type*} [Field F] [CharZero F] {B d f : F} (hf : f ≠ 0) :
    evalRadixTree 3 60 ![f, d, B] b3_cf0_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf0_Gn ≠ 0 := by
  have heq : evalRadixTree 3 60 ![f, d, B] b3_cf0_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf0_Gn =
      (-1 : F) * f ^ 0 := by
    simp only [b3_cf0_Gp, b3_cf0_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)

def b3_cf1_Up : BlockTree := (BlockTree.leaf 2 [(0, 0x3686b8), (2, 0x20d9), (3, 0xd2), (60, 0xc2100), (62, 0x41a), (120, 0x29a90), (122, 0x7bc), (180, 0x2a30), (240, 0x7e90), (3599, 0xf1bc948), (3601, 0x21d68), (3659, 0x35d45f0), (3661, 0x13560), (3662, 0x438), (3719, 0xcb5b60), (3779, 0x9e340), (3780, 0xe808), (3838, 0x42bdf0), (3839, 0x1da9c0), (7199, 0xb17164), (7201, 0xac44), (7259, 0x403008), (7320, 0x3f48), (7378, 0x1bcf240), (7379, 0x18b820), (10799, 0xc07b0), (10918, 0x1126230), (10919, 0x69780), (14458, 0x2c7ea0), (14459, 0x8ca0)])
def b3_cf1_Un : BlockTree := (BlockTree.leaf 3 [(0, 0x95fa6), (60, 0x2100c), (62, 0x3c), (120, 0x5208), (180, 0x4650), (3597, 0xea8e8ef7), (3599, 0x243f51), (3601, 0x187e), (3657, 0x342129ae), (3659, 0x77a42), (3717, 0xbad6bcc), (3719, 0x4fc2c), (3720, 0x6720), (3777, 0x303fb58), (3897, 0x857be0), (7197, 0x155b8), (7199, 0x326d6), (7257, 0x2c7ea0), (7259, 0x39594), (7260, 0x1518), (7317, 0x1581780), (7318, 0x2babb0), (7437, 0x857be0), (10797, 0x1405c8), (10799, 0x7404), (10857, 0x14942a0), (10858, 0x171240), (10977, 0x2c7ea0), (14397, 0x641ce8), (14398, 0x278d0), (14517, 0x4f1a0)])
def b3_cf1_Wp : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def b3_cf1_Wn : BlockTree := (BlockTree.leaf 0 [])
def b3_cf1_Gp : BlockTree := (BlockTree.leaf 0 [])
def b3_cf1_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def b3_cf1_Rp : BlockTree := (BlockTree.leaf 2 [(0, 0x1eaba5c), (2, 0x12b31), (3, 0x672), (3599, 0x87f994f8), (3601, 0x139c78), (3603, 0x1a4), (7199, 0x62e40f4), (7201, 0x32c1c), (10801, 0x19c8)])
def b3_cf1_Rn : BlockTree := (BlockTree.leaf 3 [(0, 0x5459c6), (3, 0x19), (3597, 0x83f02c257), (3599, 0x146c511), (3601, 0xa348), (7199, 0x226596), (7201, 0xa92)])
lemma b3_cf1_cert : checkComb2Tree (2 ^ 56) 3 60
    [5, 5, 4] [0, 1, 0] [0, 0, 0] [6, 6, 4] [0, 0, 0] [6, 0, 3]
    b3_cf1_Up b3_cf1_Un treeD9_p treeD9_n
    b3_cf1_Wp b3_cf1_Wn treeS1_p treeS1_n
    b3_cf1_Gp b3_cf1_Gn b3_cf1_Rp b3_cf1_Rn = true := by
  decide +kernel

lemma b3_cf1_G_ne {F : Type*} [Field F] [CharZero F] {B d f : F} (hf : f ≠ 0) :
    evalRadixTree 3 60 ![f, d, B] b3_cf1_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf1_Gn ≠ 0 := by
  have heq : evalRadixTree 3 60 ![f, d, B] b3_cf1_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf1_Gn =
      (-1 : F) * f ^ 0 := by
    simp only [b3_cf1_Gp, b3_cf1_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)

def b3_cf2_Up : BlockTree := (BlockTree.node (BlockTree.leaf 5 [(0, 0x34867cf20), (2, 0x1976f7e), (4, 0x1450), (60, 0xbac0a7a0), (62, 0x59dcfc), (64, 0xbb8), (120, 0x297bd300), (122, 0xe6388), (180, 0x9787680), (182, 0x94410), (240, 0x2ba1240), (242, 0x119d0), (359, 0x4045200), (360, 0x9e3400), (3597, 0x10d9a531db0c0), (3599, 0x7b1659777c), (3602, 0x70f593), (3603, 0x9e16), (3604, 0x640), (3657, 0x3be968a9ed80), (3659, 0x1b5a02daf8), (3717, 0xd505b25c700), (3719, 0x617b65450), (3721, 0x246e40), (3722, 0x1f9dac), (3777, 0x2f55bad4a00), (3779, 0x15ade6ce0), (3780, 0x3647820), (3782, 0x106f8), (3837, 0xa512672c00), (3839, 0x21f93780), (3897, 0x1ff3989000), (3899, 0x2be06c00), (3900, 0x1cd6d00), (3957, 0x1a54efb000), (3958, 0x1c3e60900), (3959, 0x43fa580), (4077, 0x3e9211000), (7196, 0xe01c7d800dc28), (7198, 0x40a53b8ef50), (7200, 0x16acfbc8), (7256, 0x31cd72135e950), (7258, 0xe5cebd8b20), (7260, 0xf8acf0), (7261, 0x9fb604), (7262, 0xc0450), (7316, 0xb1149f4cada0), (7318, 0x33b98c2840)]) (BlockTree.node (BlockTree.leaf 7324 [(0, 0x563e908), (1, 0x16f441e0), (3, 0x1950), (57, 0x2765c8a10540), (59, 0x12b3936280), (117, 0x8d554d87480), (120, 0x40acf220), (121, 0x1819ec0), (177, 0x14480dcd500), (178, 0x898d53d100), (179, 0xa48995000), (180, 0x44988c0), (237, 0x16e22b77a00), (298, 0xcb5ab7400), (356, 0x7e7c455d800), (357, 0x2bfeb3f400), (3477, 0xa2fd7f022edc), (3479, 0xa741a65368), (3481, 0x129d404c), (3483, 0x11d30), (3537, 0x243ab23d6df8), (3539, 0x25560ef850), (3541, 0x122fde58), (3597, 0x83095c28670), (3599, 0x165ed94da0), (3657, 0x2497230a9e0), (3660, 0x1b7c1580), (3661, 0x4a2860), (3718, 0x111dda16e00), (3719, 0xad27c6280), (3720, 0x21fd2c0), (3776, 0x38c69f57a000), (3777, 0x2fb6f2e6b80), (3838, 0xb14885800), (3896, 0x16e9fdb9c000), (3897, 0x41fe0dee00), (7077, 0x117109380), (7078, 0x28abbe400), (7079, 0x52b0c87f0), (7081, 0x3bf1b40), (7137, 0x229bfe3400), (7138, 0x1997472600), (7139, 0xabd539360), (7197, 0xdfd1f55800), (7200, 0x2eb2e20), (7258, 0xcce59b0c00), (7259, 0x414006780), (7260, 0x735b40)]) (BlockTree.leaf 14640 [(0, 0x5b26b205a800), (1, 0x3118dd16e00), (62, 0x40e354000), (120, 0x15c4b10a1000), (121, 0x271b4aa000), (3361, 0xac75cba80), (3362, 0x9f8e11c00), (3363, 0x220f17e40), (3421, 0x9df11a8300), (3424, 0xdd7c0), (3482, 0x3bfe101000), (3483, 0x90d6db80), (3484, 0x34bc0), (3540, 0x4505ab361000), (3541, 0x174f60ed000), (3602, 0xa6dad800), (3660, 0x96b92f9e000), (3661, 0xb67f5c400), (6961, 0x270ba61bc0), (7022, 0x5c8d63d00), (7023, 0x43fa580), (7080, 0x185148775e00), (7081, 0x4d4a348e00), (7142, 0x9450c00), (7200, 0x1ee4399d800), (7201, 0x1a1231c00), (10620, 0x317e8a72800), (10621, 0x57fd67e80), (10740, 0x271b4aa000), (10741, 0x172c9e00)])))
def b3_cf2_Un : BlockTree := (BlockTree.node (BlockTree.leaf 4 [(0, 0x1f560a1640), (2, 0x2cc771b6), (4, 0x88c32), (6, 0x32), (60, 0x6f6ad9a00), (62, 0x9f3acbc), (64, 0x16e54), (120, 0x18c199c80), (122, 0x23478d8), (124, 0x10158), (180, 0x57e31f00), (182, 0x7109d0), (184, 0x5a0), (240, 0x150ad100), (242, 0x131dc0), (300, 0x7a9b800), (301, 0xd2f000), (302, 0x13c680), (420, 0x1da9c00), (3599, 0x1160ce4a6b64), (3601, 0xe291d27c), (3602, 0x1127b9e4), (3659, 0x3dc9fcd5788), (3661, 0x32806038), (3662, 0x40d6c28), (3663, 0xb387a), (3664, 0x1a0f4), (3719, 0xdbae236f10), (3721, 0xa28d930), (3724, 0x168), (3779, 0x3084cd9920), (3782, 0x7b7c80), (3839, 0xa21b46740), (3841, 0x8303100), (3842, 0x26e440), (3899, 0x50ce4b680), (4018, 0xbbb633000), (4019, 0xd0918e00), (7196, 0x243e3517fcdff38), (7198, 0x725447286bb8), (7200, 0x588141ed6), (7202, 0x16ecdb6), (7203, 0x14f718), (7204, 0x42f0), (7256, 0x80dd2ea73500f0), (7258, 0x1967cc085ff0), (7260, 0x13ff258ec), (7316, 0x1ca2f11f868ce0)]) (BlockTree.node (BlockTree.leaf 7322 [(0, 0x5a2aecc56e0), (4, 0xfdea8), (58, 0x65d4b8ae47bc0), (60, 0x14508f717c0), (62, 0xc8a41af0), (63, 0xfb84ac0), (64, 0xf5370), (118, 0x16b74d1123380), (120, 0xa45d51b380), (121, 0xcf262e900), (178, 0x52a5bbd7bf00), (238, 0x4756c921e00), (240, 0x54e4d86600), (241, 0x1bcf24000), (298, 0x14ae0e965c00), (299, 0x83fc1bdc00), (418, 0x20ff06f7000), (3478, 0x16868100), (3480, 0x12e586350a60), (3482, 0x2c0ac38d0), (3484, 0xef04c), (3538, 0x5ddb19800), (3540, 0x42dba3050c0), (3542, 0x4d49ce40), (3544, 0x47748), (3598, 0x8f2153b000), (3600, 0xdfb6efe980), (3602, 0xc6979020), (3603, 0x640fb90), (3604, 0x7e90), (3658, 0x5ad76559000), (3660, 0x11eef88b300), (3661, 0x149756c4c0), (3718, 0xf4523d28800), (3719, 0x1ffb4b4dc40), (3780, 0x71f3ca8400), (3781, 0x121adb700), (3838, 0x37e904b0c000), (3839, 0x16611e34900), (3958, 0x36fe60f1000), (7078, 0x2a3c31e00), (7082, 0x1abf9fe0), (7084, 0x18858), (7138, 0x8365f08000), (7142, 0x38076ba0), (7143, 0x92aae0), (7198, 0x82b39d02c00), (7200, 0xdc30d2f200)]) (BlockTree.leaf 14523 [(0, 0xbad5df440), (57, 0x2395e25b1800), (58, 0x31b90e4e400), (119, 0x39647f4c00), (120, 0x4bb3e200), (177, 0x45f6d3824000), (178, 0x12f13825800), (297, 0x24a995f6000), (3477, 0x27986ec200), (3481, 0x52d7210), (3537, 0x5164001d000), (3539, 0x55efd02600), (3540, 0x2306e7580), (3597, 0x25962e464800), (3598, 0x1cc19a01e00), (3659, 0xc215ab400), (3660, 0x6f3c900), (3717, 0x2859936a0800), (3718, 0x713f081a00), (3837, 0xc388752000), (7077, 0x128f73eaf00), (7079, 0xb5d881680), (7080, 0x131e68c0), (7137, 0x128f73eaf000), (7138, 0x70ad089d00), (7199, 0xe31ba600), (7257, 0xa95c312e400), (7258, 0x135f4c1400), (7377, 0x2096be3000), (10677, 0x37ae5bc0d00), (10678, 0x83fc1bdc0), (10797, 0x107f837b800), (10798, 0x138da5500), (10917, 0x22c2ed000)])))
def b3_cf2_Wp : BlockTree := (BlockTree.leaf 0 [(0, 0x2)])
def b3_cf2_Wn : BlockTree := (BlockTree.leaf 0 [])
def b3_cf2_Gp : BlockTree := (BlockTree.leaf 0 [])
def b3_cf2_Gn : BlockTree := (BlockTree.leaf 0 [(0, 0x1)])
def b3_cf2_Rp : BlockTree := (BlockTree.leaf 5 [(0, 0x1d8ba60590), (2, 0xe52ad26), (4, 0xd2e4), (3597, 0x97a6cebe07fc0), (3599, 0x453c97373ac), (3602, 0x3e3ac0b), (3605, 0xa), (7196, 0x7e1006962732a8), (7198, 0x245cf89c8a50), (7200, 0xc8b7dd38), (7203, 0xb580), (10796, 0x5bae906d33c7c), (10798, 0x5e1d0ecb668), (10800, 0xbad4325c), (10802, 0x3498), (10803, 0x18c), (14398, 0x2fcdbe5f30), (14400, 0xff7bcf0), (18000, 0x63b370)])
def b3_cf2_Rn : BlockTree := (BlockTree.leaf 4 [(0, 0x11a065a1f80), (2, 0x19302d75e), (4, 0x4d2f02), (6, 0xdc), (3599, 0x9c6740868504), (3601, 0x7f747e18c), (3602, 0x9a3c563c), (3604, 0x51636), (3605, 0x7bc), (7196, 0x1462fddd7b89fdf8), (7198, 0x404f69049f7f8), (7200, 0x31be0d5886), (7202, 0xaf438b6), (7203, 0x62190), (7205, 0x78), (10798, 0xaa1398e84260), (10800, 0x186a1dfff0), (10802, 0x29ffd84), (14400, 0x162b79ae0), (14402, 0x1fe780), (14403, 0xd8)])
lemma b3_cf2_cert : checkComb2Tree (2 ^ 80) 3 60
    [10, 9, 7] [0, 1, 0] [0, 0, 0] [10, 10, 7] [0, 0, 0] [10, 0, 5]
    b3_cf2_Up b3_cf2_Un treeD9_p treeD9_n
    b3_cf2_Wp b3_cf2_Wn treeS2_p treeS2_n
    b3_cf2_Gp b3_cf2_Gn b3_cf2_Rp b3_cf2_Rn = true := by
  decide +kernel

lemma b3_cf2_G_ne {F : Type*} [Field F] [CharZero F] {B d f : F} (hf : f ≠ 0) :
    evalRadixTree 3 60 ![f, d, B] b3_cf2_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf2_Gn ≠ 0 := by
  have heq : evalRadixTree 3 60 ![f, d, B] b3_cf2_Gp - evalRadixTree 3 60 ![f, d, B] b3_cf2_Gn =
      (-1 : F) * f ^ 0 := by
    simp only [b3_cf2_Gp, b3_cf2_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 0 hf)

def b3_Pp : List (ℕ × ℕ) := [(2, 0x284d93a5ac90a95ab62b0eebca), (3, 0x5e3deadaca08f573baa5e7152), (5, 0x17bd4b3d5aaf3dfb5b53aa6), (6, 0x1ca1846a02244e8553fd8), (8, 0x2e5c30a53b9c31c519f), (10, 0x22e48fb27e5a581a), (12, 0x4573cebb5488), (16, 0x2648)]
def b3_Pn : List (ℕ × ℕ) := [(0, 0x1bfcd84430ad924488af5e41e5fd), (1, 0x8ff0ca1d1b6a2e2c6cdbe5a2c9e), (4, 0x4a03578076b82a1f26cb9c9a), (7, 0x5e65e0aea5c4bc0a82da), (9, 0xc8ad76f4524c157f0), (11, 0x3f8c6bb290e030), (13, 0x1df20adba0), (14, 0x42e4d94), (15, 0x373340)]
def b3_Pm : List (ℕ × ℕ) := [(0, 45), (1, 12), (2, 84), (3, 28), (4, 1), (5, 78), (6, 12), (7, 8), (8, 58), (9, 100), (10, 67), (11, 96), (12, 41), (13, 11), (14, 9), (15, 18), (16, 3)]
def b3_Qp : List (ℕ × ℕ) := [(0, 0x6d0f3e05ab9bb5a8c333bde23b12be3f17d52cbe5351a4), (4, 0x24a40171fdbb4ef921521b1f4b6c97f80cfc8dc94d4), (6, 0x1a51f9cd55bd1769f3b0f4275b8fe234ff3c0340), (8, 0x1622fa445c020fe9a487df08e354bde7826059c), (10, 0x1a523f158992f3875ad632a08fdb1fa6ff90), (11, 0x56b3384cacd83d2f7ea236e77dec77bca7), (14, 0x2203162b13f4d8576401b99c6917580), (16, 0x3cee7d9af62ca4373d8df1d42ed0), (18, 0x1f5e6c47026d2e8125b121da8), (20, 0x4df6616737f091181f7e0), (22, 0x35651bc16be456400), (24, 0x1195e599778a0), (27, 0x2328)]
def b3_Qn : List (ℕ × ℕ) := [(1, 0xe8ce3370d6c6c7c20a51fe1c1c2d1945965bd299cf0a8), (2, 0x19bcb347e07ec923e15a365e5f0f875f3dcc6513ac7f8), (3, 0x15b958b137c64f8e837a7513feed69e753313f8f47c4), (5, 0x2e3bb4632085b5ed9da8e0bf151027b4d937a576e), (7, 0x14b24a24b335ee14461ad70bac46b999ee6e1036), (9, 0xa235c4ad960da814bad09fc431b0f2e1ab5f4), (12, 0x973080f537f99f7b8f6f9b9acff718e4), (13, 0x2e17eb027df97e7d28de3354ef0daf39), (15, 0xdafdab55fbfdec74ad555af8031e8), (17, 0xc96276ba5a5030bbb51374e31e), (19, 0x3a1a0c35013ec2a4892e3f5), (21, 0x4acbb702e6238790bd7), (23, 0x20845000ddacb68), (25, 0x52af984e58), (26, 0x1958480)]
def b3_Qm : List (ℕ × ℕ) := [(0, 19), (1, 44), (2, 40), (3, 91), (4, 19), (5, 64), (6, 37), (7, 71), (8, 45), (9, 16), (10, 77), (11, 89), (12, 48), (13, 9), (14, 44), (15, 10), (16, 76), (17, 82), (18, 90), (19, 86), (20, 47), (21, 71), (22, 72), (23, 55), (24, 16), (25, 12), (26, 29), (27, 11)]
def b3_Am : List (ℕ × ℕ) := [(0, 19), (1, 82), (2, 19), (3, 100), (4, 30), (5, 12), (6, 88), (7, 5), (8, 52), (9, 8), (10, 99), (11, 58), (12, 11), (13, 56), (14, 91), (15, 78), (16, 51), (17, 53), (18, 1), (19, 71), (20, 46), (21, 51), (22, 47), (23, 64), (24, 31), (25, 71), (26, 66)]
def b3_Bm : List (ℕ × ℕ) := [(0, 72), (1, 47), (3, 81), (4, 63), (5, 86), (6, 87), (7, 7), (8, 97), (9, 51), (10, 15), (11, 43), (12, 33), (13, 50), (14, 67), (15, 83)]

lemma b3_cert : checkModBezout101 (2 ^ 208) 66 16
    b3_Pp b3_Pn b3_Pm b3_Qp b3_Qn b3_Qm b3_Am b3_Bm = true := by
  decide +kernel

def b3_P_tree_p : BlockTree := BlockTree.leaf 0 b3_Pp
def b3_P_tree_n : BlockTree := BlockTree.leaf 0 b3_Pn
def b3_Q_tree_p : BlockTree := BlockTree.leaf 0 b3_Qp
def b3_Q_tree_n : BlockTree := BlockTree.leaf 0 b3_Qn
def b3_el1_Up : BlockTree := (BlockTree.leaf 0 [(0, 0x2305f0c26fb8fecb93cfad2f), (1, 0x8e9307a062a1f0609933dca), (3, 0x23c7957f1884e4780543c), (4, 0x109fb289d82ce93cb3cb), (6, 0x450d30754a864ae93), (8, 0x60f9fef56861e6), (10, 0x71333922ebe), (12, 0x18e78674), (3603, 0x3d7aa0be905e1bed32a0), (3605, 0x5a3ec78da5ac67634), (3606, 0xee49a402fb75339a), (3608, 0x2d370b79c9aeda), (3610, 0x1125ef26fe0), (3612, 0x1135b18), (7205, 0x7659a76b984c2090), (7206, 0x4f1b688c5ad1830), (7208, 0x10956444727b0), (7210, 0x422963310)])
def b3_el1_Un : BlockTree := (BlockTree.leaf 2 [(0, 0xd891907200c22299367c25), (3, 0xbe2e40823359c0bafc), (5, 0x13317c616f5044e8), (7, 0x1ea5413152ee2), (9, 0x107d32fd3c), (11, 0x19e5c4), (3599, 0x1a403089f093a71a542e14), (3600, 0x7cc93fc75da3ea1cb18d2), (3602, 0x38d518c669c47c8eb1a), (3605, 0x90bb1d265266bdc), (3607, 0x8be1d26b1800), (3609, 0x15fffa464), (7201, 0x6d7fb1889a8a2b1708), (7202, 0x22e9a432f99f1172f0), (7205, 0x39f675704c6628), (7207, 0x27e484cedc0), (7209, 0x4923a20)])
def b3_el1_Wp : BlockTree := (BlockTree.leaf 2 [(0, 0xacf9d43f05f6fcb762587), (3, 0x423c0894fe5aae95b0), (6, 0x340a0dbe2c6852), (8, 0x2f6bc03781e), (10, 0x70cf59c), (3602, 0x35ba7d0aa5775145b6), (3603, 0x28c45ca322b0538a8), (3605, 0x695863c6fcde80), (3608, 0x459926b68), (3610, 0xbb3c8)])
def b3_el1_Wn : BlockTree := (BlockTree.leaf 0 [(0, 0xbaca596253daa43dbefe465), (1, 0x3b8e6e1f59cefcb6eefbbd6), (3, 0xc8e7264e4815f3cb99c), (4, 0x52d1a25edeee3a6812d), (6, 0xc49e277b6101fb41), (7, 0x4656053da3ba158), (9, 0xffc9b5b278a6), (11, 0x59b0ad27c), (13, 0x50c44), (3602, 0x30b2704dcd20bf436482), (3603, 0xf86ce79451cfde8f73c), (3606, 0x1af60885b542790e), (3608, 0x8779ffe3a656), (3609, 0xd07b252488), (3611, 0xa95fb64)])
def b3_el1_Gp : BlockTree := (BlockTree.leaf 0 [])
def b3_el1_Gn : BlockTree := (BlockTree.leaf 3 [(0, 0x16)])
lemma b3_el1_cert : checkComb2Tree (2 ^ 152) 3 60
    [13, 0, 2] [6, 0, 2] [13, 0, 1] [6, 0, 3] [3, 0, 0] [16, 0, 0]
    b3_el1_Up b3_el1_Un b3_cf0_Rp b3_cf0_Rn
    b3_el1_Wp b3_el1_Wn b3_cf1_Rp b3_cf1_Rn
    b3_el1_Gp b3_el1_Gn b3_P_tree_p b3_P_tree_n = true := by
  decide +kernel

lemma b3_el1_G_ne {F : Type*} [Field F] [CharZero F] {B d f : F} (hf : f ≠ 0) :
    evalRadixTree 3 60 ![f, d, B] b3_el1_Gp - evalRadixTree 3 60 ![f, d, B] b3_el1_Gn ≠ 0 := by
  have heq : evalRadixTree 3 60 ![f, d, B] b3_el1_Gp - evalRadixTree 3 60 ![f, d, B] b3_el1_Gn =
      (-22 : F) * f ^ 3 := by
    simp only [b3_el1_Gp, b3_el1_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hf)

def b3_el2_Up : BlockTree := (BlockTree.node (BlockTree.leaf 3 [(0, 0x35fc5f7fe60402390325bd3a308655a96886024f58), (1, 0xd1cbcad7d25cdeea3da591a86f64b23b25eace00), (4, 0x7f019fd09844d52c196c54fcceb08c23c0e1f6), (7, 0x25bba86d16e6a2b3d9e31553b031d64fa02), (10, 0x15b7405b59818e49983fb28d37f130d), (13, 0x288df79b20e91c0390333e31a3e), (15, 0x316e9204dba4ef3ca80e6f5a), (17, 0x128649ef5dc73b0813b04), (19, 0x2767f051fe54f6e68), (21, 0x1aee640823b08), (24, 0x708), (3597, 0x405b6165036a4ed1fa38195158ccc5483e3333d565f50), (3601, 0xf6da310e9c88cb1ff7d4817811a66e4b0c18da8e4), (3603, 0x333f10bc3359ca72562980bc7a35065ff2af4d8), (3606, 0x29d0b368ba832c925e8347859c6cc561d64), (3607, 0x14127a61192f4afc66519f2c39a73b7dae), (3609, 0x7fa5d5d68b290e5d1a296a85bd5edba), (3612, 0x5022e7299a046adab0fd2799b54), (3614, 0x4c113c23f586b50c6d64780c), (3616, 0x1d25a4256edabf64569cc), (3618, 0xb4a7e22e8681eb098), (3620, 0x1abf1aee3b6144), (3622, 0x616d46f90), (3623, 0x54c978), (7199, 0x4482ba9291f12d770807ab87fee4529c7822769f58), (7203, 0xa687302e557808ec3734495facc03b4c452cf0), (7205, 0xe7ee84e0f27f11cda402a0f933d93d920a8), (7206, 0x745728e803e3304a46ec21f06ced9d2910), (7208, 0xbc0a291e693c9737ee779c9c9c9dd9c), (7209, 0x70e168fc214fef8d83600575c533fc), (7211, 0x3205810dce6266011e2ef088b4e4), (7213, 0x28e422fe995dfdf4be95c3cf0), (7216, 0x236fd3ed6b00ca43c11c), (7218, 0xc57370a29cdb8870), (7220, 0x92f571a1c6a0), (10801, 0x1699823831f8f602ecb9f9504814728e7087c20), (10802, 0x1d0059ae4c2edf10921e5f6461b4dddddee880), (10803, 0x107d7bca62fa1af5ae6a4e69f8f7ad3a45480), (10805, 0x1e703b0e26300e1ff20c3fbdc1928c04c30), (10808, 0x2d7d2de963542ba797d2280d9a37e70), (10811, 0x3d57fcae7a0b671de4105e55b80), (10813, 0x77569f330611d5ea5923d0d0), (10815, 0x380d16927939bf5a11430), (10817, 0x67445ee12c2cbae80), (10819, 0x15eb615563420), (10820, 0x2de2751880), (10821, 0x1422420), (14403, 0x2603012c7c085f607491b2f8e9454932360)]) (BlockTree.leaf 14407 [(0, 0x54af7d2a9d4355ffeb2fd3acc05c7e8660), (1, 0x3c263e75ef65e7db9b90864691e323c60), (3, 0x1117f5079acb3bca3774eea07109040), (4, 0x998f87fea21ab95318ad17e0bbfd0), (6, 0x70dbdbb4ecb78e3d3349fab8a0), (7, 0xc3afd835f6aad2879c272fda0), (9, 0x1fa3700c9b6d9b9e9c9b360), (11, 0xf48d7b207ed59a11000), (13, 0x1651946e380fc240)]))
def b3_el2_Un : BlockTree := (BlockTree.node (BlockTree.leaf 2 [(0, 0xef5e2bbb2279aa57c876bfcc860e0edec420a3ad40), (3, 0x40f603fa858541f4ac0bb725ad81806dab3d02c8), (4, 0x5c2f43f8ddf69ffcc312827ab77acecbd5704a0), (6, 0x1076dc8495880dfa17cd1d7bda01220c6e16a), (7, 0x33523d34f66701daaed8bd3ff4684d96b1c6), (9, 0x8e3d696c717679f9dbef2dabcc8451a3c), (10, 0x1b077e493c0200c4510154772e649860), (12, 0x229c8328122a1b1d7f254f6b694), (13, 0x48f56f6247aeee6feab3eafad51a), (15, 0xd40364060bb676debc886ff1c), (17, 0x8ac2cb15eff4f5a0fb7298), (19, 0x1e83661bdbe4beba94b), (21, 0x270092a72b8d080), (23, 0x991a4fe300), (24, 0x790bfd0), (3599, 0x953bc7df1a785dba61e64220cde9abc8e9467f9d36a0), (3600, 0xd84f98948fec230074044dda06dc58e2b7dd3e4ae50), (3601, 0x79aac58d46651e65a9e07e34546a5305b5143661d0), (3603, 0x9289006ecd3d738750e936f6d424d5c30b5988f4), (3605, 0x337e03c3afd52b6b44d8db349b36801fec8f8), (3606, 0x64a6a710bf63461f469d61f865a6b8e38bcc), (3609, 0x17a1479cd0eb89ad51e03f6621d86205c), (3611, 0x8405a7585161acc2b0258a4d59944), (3612, 0x9bd1c2ce7decd68b72b418c30fc4), (3614, 0x16ff681084913ef8aa6de67c60), (3616, 0xc77c89271645d06c036672), (3618, 0x4889aeb4a3819296dba), (3620, 0x156a5ea397b340f8), (3622, 0x14351c62e288), (7199, 0x1216c2e4bd63ec54a704a32ac3a033da4ad23e038a8), (7201, 0x5899829bc4fad8d4c98ecbc8b7c1ab5f9e795cd8), (7202, 0x3073c46f981d680f4d7b0799aac183fac84ca438), (7203, 0x5d6d7fc160de4d6bfc011c33e3d1647609eb3f8), (7205, 0x566015a8e0454d6c51d602da0df07bfa263cc), (7208, 0x496e401cab320a653248cfa188cac9560), (7211, 0x6ffb1d7261e48b16e43a6098a2608), (7213, 0xde1cefb25af6514ee096225cb4), (7215, 0x456c2df2bdda0f04cb2d9f8), (7216, 0x1902d545457f3ade795d0), (7218, 0x708dcd14dd73f38bac), (7220, 0xd9a6b007881bfc), (7222, 0x2545db63b0), (7223, 0x215bce0), (10801, 0x96e8447f7f3c5a348fd191499f3e36bf6306620), (10805, 0x1f5bc93999af5fcb05fbcca09308f447a450), (10807, 0xa9d7e6e7825937b2afbc713973cae7940), (10808, 0x13afb611aa1b8143109a6ea91f7b0150), (10810, 0xf1a26e97d2a3579780b00c4e6c2c0)]) (BlockTree.leaf 10813 [(0, 0x28755dd69fd581e9c22672c54868), (2, 0x1ab38bc4693bfc1332ee0076b0), (4, 0x1800051ac2d7925140ebe10), (6, 0x5c963d9b31b78461710), (8, 0x46dd341b7f27f88), (3592, 0x13abcb7cc7ddeecc27d83304a6cc2ceb43a0), (3596, 0x402c3d26756bf840a3d5231fc51dfe00), (3599, 0x6844e3b6470401c6ed6a0e6d8600), (3602, 0x6811a12952fcfa91f5c45980), (3604, 0x6a5df3578fcf93a5156c0), (3606, 0x17229eae92a386d730), (3608, 0xb5462b6bb65c0), (3609, 0x94b180ad40)]))
def b3_el2_Wp : BlockTree := (BlockTree.leaf 1 [(0, 0x10c479637fea42e965502c966706e9a37cc7d2), (1, 0x240341ea6d3866a8bb401a33d6745f817c090), (2, 0x1d20d02e625f415263c3e4f3621190d37260), (4, 0xb4a777cfa46efc796c905a2a527c3fcb2), (7, 0x192294b00b9117f4b49eba1c14eb5b), (10, 0x24c1f97115c5544e99845eb46c), (13, 0x1892b3f134b04c01767db3), (15, 0x1d6d0b356b457679701), (17, 0x853ee2690f59388), (19, 0x7ef8f02b11c), (3602, 0x45f10c6654dc349cff727c82510ed899d4), (3603, 0x9ca29bfa546f31901b3bbb0fb76a21220), (3604, 0x6d1a293145add129c528834366097140), (3606, 0x1cf6ada1adc7210089b8fe1f047e24), (3607, 0x14508613496994a28b3a24074c026), (3609, 0x6a0194635759d3d5f8f8e2f16), (3610, 0x1ad1681f2fb3ac5dc0970b54c), (3612, 0x321e50233270b0e2732a68), (3614, 0x72df757ceab727748c), (3615, 0x1bd80e800586997ae), (3617, 0xe031c3fcdbac2), (3619, 0x77fff2608), (3620, 0x626e98)])
def b3_el2_Wn : BlockTree := (BlockTree.leaf 0 [(0, 0x8ad5afa87f4c0111a3087b6cb1393c9b988afe), (4, 0x165b475e7d8a87e9023947da4901ee7bbca), (6, 0xd49c1d3d1d6fe7b95b1f896d9bbe63d), (7, 0x22cc1efa0ca7ac951d0ec989bed4b24), (9, 0x56fd36cb9a10591f537061a7f992), (10, 0x356728344f0855236fbcba41402), (12, 0x6519fecf16f8c3ac2d12bfa0), (13, 0x1f8d19dff27e9b74c37e89a), (15, 0x83f3d7c9fcf05cf6fc9c), (17, 0x4a8c9cd5a741b82a8), (19, 0xa277080ca5e4c), (21, 0x324d21870), (22, 0x2a489c), (3602, 0x2431dcd11dd5cbde0bdfba088f11486934c), (3606, 0x7994ebc69279ee0ff477a2f08845a54), (3609, 0xcb2bb63fa25e93e5bd6b5da2c78), (3612, 0xc427f6668dce27169651adc), (3614, 0x7ed2e37392f93a712158), (3617, 0x78d293a8f52fcc8), (3619, 0xed75fc7e2d0)])
def b3_el2_Gp : BlockTree := (BlockTree.leaf 6 [(0, 0x1)])
def b3_el2_Gn : BlockTree := (BlockTree.leaf 0 [])
lemma b3_el2_cert : checkComb2Tree (2 ^ 232) 3 60
    [27, 0, 4] [6, 0, 2] [22, 0, 1] [10, 0, 5] [6, 0, 0] [27, 0, 0]
    b3_el2_Up b3_el2_Un b3_cf0_Rp b3_cf0_Rn
    b3_el2_Wp b3_el2_Wn b3_cf2_Rp b3_cf2_Rn
    b3_el2_Gp b3_el2_Gn b3_Q_tree_p b3_Q_tree_n = true := by
  decide +kernel

lemma b3_el2_G_ne {F : Type*} [Field F] [CharZero F] {B d f : F} (hf : f ≠ 0) :
    evalRadixTree 3 60 ![f, d, B] b3_el2_Gp - evalRadixTree 3 60 ![f, d, B] b3_el2_Gn ≠ 0 := by
  have heq : evalRadixTree 3 60 ![f, d, B] b3_el2_Gp - evalRadixTree 3 60 ![f, d, B] b3_el2_Gn =
      (1 : F) * f ^ 6 := by
    simp only [b3_el2_Gp, b3_el2_Gn, evalRadixTree, shiftList, evalRadixFlat,
      Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; try ring
  rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hf)

theorem branch3_impossible {F : Type*} [Field F] [CharZero F]
    {B d f : F} (hf : f ≠ 0) (hd9 : 2 * d - 9 = 0)
    (ht0 : evalRadixTree 3 60 ![f, d, B] treeS0_p - evalRadixTree 3 60 ![f, d, B] treeS0_n = 0)
    (ht1 : evalRadixTree 3 60 ![f, d, B] treeS1_p - evalRadixTree 3 60 ![f, d, B] treeS1_n = 0)
    (ht2 : evalRadixTree 3 60 ![f, d, B] treeS2_p - evalRadixTree 3 60 ![f, d, B] treeS2_n = 0) : False := by
  have hd9_t : evalRadixTree 3 60 ![f, d, B] treeD9_p - evalRadixTree 3 60 ![f, d, B] treeD9_n = 0 := by
    have heq : evalRadixTree 3 60 ![f, d, B] treeD9_p - evalRadixTree 3 60 ![f, d, B] treeD9_n = 2 * d - 9 := by
      simp only [treeD9_p, treeD9_n, evalRadixTree, shiftList, evalRadixFlat,
        Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; try ring
    rw [heq]; exact hd9
  have hcf0_c := comb2_tree_identity ![f, d, B] b3_cf0_cert
  rw [hd9_t, ht0, mul_zero, mul_zero, add_zero] at hcf0_c
  have hcf0 := (mul_eq_zero.mp hcf0_c.symm).resolve_left (b3_cf0_G_ne hf)
  have hcf1_c := comb2_tree_identity ![f, d, B] b3_cf1_cert
  rw [hd9_t, ht1, mul_zero, mul_zero, add_zero] at hcf1_c
  have hcf1 := (mul_eq_zero.mp hcf1_c.symm).resolve_left (b3_cf1_G_ne hf)
  have hcf2_c := comb2_tree_identity ![f, d, B] b3_cf2_cert
  rw [hd9_t, ht2, mul_zero, mul_zero, add_zero] at hcf2_c
  have hcf2 := (mul_eq_zero.mp hcf2_c.symm).resolve_left (b3_cf2_G_ne hf)
  have hel1 := comb2_tree_identity ![f, d, B] b3_el1_cert
  rw [hcf0, hcf1, mul_zero, mul_zero, add_zero] at hel1
  have hP_ev := (mul_eq_zero.mp hel1.symm).resolve_left (b3_el1_G_ne hf)
  rw [b3_P_tree_p, b3_P_tree_n, evalRadixTree_uni3 f d B b3_Pp (by decide),
      evalRadixTree_uni3 f d B b3_Pn (by decide)] at hP_ev
  have hel2 := comb2_tree_identity ![f, d, B] b3_el2_cert
  rw [hcf0, hcf2, mul_zero, mul_zero, add_zero] at hel2
  have hQ_ev := (mul_eq_zero.mp hel2.symm).resolve_left (b3_el2_G_ne hf)
  rw [b3_Q_tree_p, b3_Q_tree_n, evalRadixTree_uni3 f d B b3_Qp (by decide),
      evalRadixTree_uni3 f d B b3_Qn (by decide)] at hQ_ev
  have hcast : (Int.castRingHom F).comp (Nat.castRingHom ℤ) = Nat.castRingHom F := by ext n; simp
  have hP_fin : (((toUniFlat b3_Pp).map (Nat.castRingHom ℤ) -
      (toUniFlat b3_Pn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval f = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast, Polynomial.eval_sub]
    exact hP_ev
  have hQ_fin : (((toUniFlat b3_Qp).map (Nat.castRingHom ℤ) -
      (toUniFlat b3_Qn).map (Nat.castRingHom ℤ)).map (Int.castRingHom F)).eval f = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hcast, Polynomial.eval_sub]
    exact hQ_ev
  exact no_common_root_sparse_mod101 b3_cert f hP_fin hQ_fin

end MultiplicationBudget.BReflection
