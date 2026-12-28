module

public import SignBudget.Peel

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget
namespace SignCompetition.Four

/-- A top coefficient carried by just one new register detects its old span. -/
private theorem cancel_top {m n : ℕ} {U T : Pool} {W H Z : Poly}
    (ht : Built m T) (hn : 2^m < n)
    (split : ∀ p ∈ U, ∃ a : ℝ, ∃ r ∈ T, p = C a * W + r)
    (hH : H ∈ U) (hHn : H.coeff n = 1) (hZ : Z ∈ U) (hZn : Z.coeff n = 0) :
    Z ∈ T := by
  obtain ⟨a,r,hr,er⟩ := split H hH
  obtain ⟨b,s,hs,es⟩ := split Z hZ
  rw [er, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    ((ht.bound hr).trans_lt hn), add_zero] at hHn
  rw [es, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    ((ht.bound hs).trans_lt hn), add_zero] at hZn
  have hw : W.coeff n ≠ 0 := by
    intro h
    rw [h, mul_zero] at hHn
    exact zero_ne_one hHn
  have hb := (mul_eq_zero.mp hZn).resolve_right hw
  rw [es, hb, map_zero, zero_mul, zero_add]
  exact hs

private theorem twice_half (a : ℝ) : (2 : Poly) * C (a/2) = C a := by
  rw [two_mul, ← map_add, show a/2+a/2 = a by ring]

/-- A monic product plus a linear readout has a difference-of-squares form.
The second square and the new readout use only the preceding span. -/
private theorem centered_step {m : ℕ} {U T : Pool} {W L J Z q : Poly} {a : ℝ}
    (hu : Built (m+1) U) (ht : Built m T)
    (split : ∀ p ∈ U, ∃ b : ℝ, ∃ r ∈ T, p = C b * W + r)
    (hL : L ∈ U) (hJ : J ∈ U) (hZ : Z ∈ U) (eq : q = C a * (L * J) + Z)
    (n : ℕ) (hn : 2^(m+1) = n)
    (hmain : q.coeff (n+n) = 1) (hnext : q.coeff (n+n-1) = 0) :
    ∃ H D Q : Poly, H ∈ U ∧ H.coeff n = 1 ∧ H.coeff (n-1) = 0 ∧
      D ∈ T ∧ Q ∈ T ∧ q = H^2 - D^2 + Q := by
  have hhalf : 2^m + 2^m = n := by rw [← hn, pow_succ, mul_two]
  have hpos : 0 < 2^m := pow_pos (by decide) _
  have hlt : 2^m < n := by omega
  have dn {p : Poly} (hp : p ∈ U) : p.natDegree ≤ n := (hu.bound hp).trans_eq hn
  have ha : a * (L.coeff n * J.coeff n) = 1 := by
    rw [eq, coeff_add, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le (dn hL) (dn hJ),
      coeff_eq_zero_of_natDegree_lt ((dn hZ).trans_lt (show n < n+n by omega)), add_zero] at hmain
    exact hmain
  let A := C (a * J.coeff n) * L
  let B := C (a * L.coeff n) * J
  have hA : A ∈ U := scale _ hL
  have hB : B ∈ U := scale _ hJ
  have hAn : A.coeff n = 1 := by
    dsimp [A]
    rw [coeff_C_mul]
    linear_combination ha
  have hBn : B.coeff n = 1 := by
    dsimp [B]
    rw [coeff_C_mul, mul_assoc, ha]
  have prod : q = A * B + Z := by
    have fac : (a * J.coeff n) * (a * L.coeff n) = a := by
      linear_combination a * ha
    dsimp [A,B]
    rw [eq, mul_mul_mul_comm (C _) L (C _) J, ← map_mul, fac]
  let D := C (1/2 : ℝ) * (A-B)
  have hD : D ∈ U := scale _ (U.sub_mem hA hB)
  have hDn : D.coeff n = 0 := by simp [D, coeff_C_mul, hAn, hBn]
  have hDt := cancel_top ht hlt split hA hAn hD hDn
  have twiceD : (2 : Poly) * D = A-B := by
    dsimp [D]
    rw [← mul_assoc, twice_half, map_one, one_mul]
  let M := A-D
  have hM : M ∈ U := U.sub_mem hA hD
  have hMn : M.coeff n = 1 := by simp [M, hAn, hDn]
  let c := Z.coeff n / 2
  let H := M + C c
  let Q := Z - C (Z.coeff n) * M - C (c^2)
  have hH : H ∈ U := U.add_mem hM (hu.const_mem _)
  have hc (t : ℝ) : (C t).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
  have hHn : H.coeff n = 1 := by rw [show H = M + C c from rfl, coeff_add, hMn, hc, add_zero]
  have hQ : Q ∈ U := U.sub_mem (U.sub_mem hZ (scale _ hM)) (hu.const_mem _)
  have hQn : Q.coeff n = 0 := by
    unfold Q
    rw [coeff_sub, coeff_sub, coeff_C_mul, hMn, hc]
    ring
  have hQt := cancel_top ht hlt split hA hAn hQ hQn
  have rep : q = H^2 - D^2 + Q := by
    have hAB : A * B = M^2-D^2 := by
      dsimp [M]
      linear_combination A * twiceD
    have h2c : 2 * C c = C (Z.coeff n) := twice_half _
    dsimp [H,Q]
    rw [prod, hAB, map_pow, ← h2c]
    ring
  refine ⟨H,D,Q,hH,hHn,?_,hDt,hQt,rep⟩
  have dD := ht.bound hDt
  have dQ := ht.bound hQt
  have dD2 : (D^2).natDegree < n+n-1 := by
    apply natDegree_pow_le.trans_lt
    omega
  have dQ' : Q.natDegree < n+n-1 := by omega
  rw [rep, coeff_add, coeff_sub, coeff_eq_zero_of_natDegree_lt dD2,
    coeff_eq_zero_of_natDegree_lt dQ', sub_zero, add_zero] at hnext
  have hm : H.Monic := monic_of_natDegree_le_of_coeff_eq_one n (dn hH) hHn
  have dh : H.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero (dn hH) (by rw [hHn]; exact one_ne_zero)
  have hpow := hm.nextCoeff_pow 2
  rw [nextCoeff, hm.natDegree_pow, dh, two_mul, ite_eq_right (by omega), hnext,
    nextCoeff, dh, ite_eq_right (by omega), two_smul] at hpow
  linarith

/-- Centering the degree-sixteen output also centers the quartic register.
The proof uses the same two earlier spans for both lower terms. -/
theorem centered_necessary {q : Poly} (hq : Feasible 4 q)
    (h16 : q.coeff 16 = 1) (h15 : q.coeff 15 = 0) :
    ∃ H D Q : Poly, H.natDegree ≤ 8 ∧ H.coeff 8 = 1 ∧ H.coeff 7 = 0 ∧
      D.natDegree ≤ 4 ∧ D.coeff 3 = 0 ∧ Q.natDegree ≤ 4 ∧ Q.coeff 3 = 0 ∧
      q = H^2 - D^2 + Q := by
  obtain ⟨S, hS, hqS⟩ := hq
  obtain ⟨U, W, hu, _, _, _, spS, L, hL, J, hJ, eW⟩ := hS.last
  obtain ⟨T, N, ht, _, _, _, spU, f, hf, g, hg, eN⟩ := hu.last
  obtain ⟨V, B, hv, _, _, _, spT, _⟩ := ht.last
  obtain ⟨a, Z, hZ, eq⟩ := spS q hqS
  rw [eW] at eq
  obtain ⟨H, D, Q, hH, h8, h7, hD, hQ, rep⟩ :=
    centered_step hu ht spU hL hJ hZ eq 8 rfl h16 h15
  obtain ⟨b, Y, hY, eH⟩ := spU H hH
  rw [eN] at eH
  obtain ⟨K, _, _, hK, h4, h3, _, _, _⟩ :=
    centered_step ht hv spT hf hg hY eH 4 rfl h8 h7
  have centered {p : Poly} (hp : p ∈ T) : p.coeff 3 = 0 := by
    have hlow : p - C (p.coeff 4) * K ∈ V :=
      cancel_top hv (show 2^1 < 4 by decide) spT hK h4
        (T.sub_mem hp (scale _ hK)) (by rw [coeff_sub, coeff_C_mul, h4, mul_one, sub_self])
    have hz := coeff_eq_zero_of_natDegree_lt ((hv.bound hlow).trans_lt (show 2^1 < 3 by decide))
    rwa [coeff_sub, coeff_C_mul, h3, mul_zero, sub_zero] at hz
  exact ⟨H, D, Q, hu.bound hH, h8, h7, ht.bound hD, centered hD,
    ht.bound hQ, centered hQ, rep⟩

end SignCompetition.Four
