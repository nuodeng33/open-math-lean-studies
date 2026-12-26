module

public import Ch6Upper.Eight55EqualHead
public import Ch6Upper.Eight55Model

/-!
# Independent `H`-Chart 8-Gate Model and `B224` Soundness (`eight55_arb.py`, pp. 122–123)

Formalizes the independent 55-coordinate polarized `H`-chart from `eight55_arb.py`:
- Coordinates `z 0 .. z 6 = (t, a, h9, h8, h7, h6, h3)`,
- `Q = X^4 + t X^3`, `R = X^5 + a X^3`, `H = X^10 + h9 X^9 + h8 X^8 + h7 X^7 + h6 X^6 + h3 X^3`,
- Whenever `0 ≤ Hdisc t a h9 h8`, `H_real_factorization_iff` factors `H` modulo `Span{R, Q, S, X}`
  into a real product of two degree-5 polynomials, giving `Computes (inputs ℝ) 8 (eight55HPoly z)`.
- Complete `B224` forward evaluator, Jacobian column evaluator, and discriminant lower bound.
-/

@[expose] public section

namespace Ch6Upper.Eight55H

open Polynomial MultiplicationBudget
open Ch6Upper.Dyadic224 Ch6Upper.Eight55

/-! ### 0. Local Helpers -/

private lemma natDegree_C_mul_le (c : ℝ) (P : ℝ[X]) : (C c * P).natDegree ≤ P.natDegree :=
  le_trans natDegree_mul_le (by simp)

private lemma natDegree_rLinAux_le (d : ℕ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc.natDegree ≤ d → (∀ P ∈ bs, P.natDegree ≤ d) →
      (rLinAux acc cs bs).natDegree ≤ d
  | _acc, [], _, hacc, _ => hacc
  | _acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs =>
    natDegree_rLinAux_le d (acc + C c * b) cs bs
      (natDegree_add_le_of_degree_le hacc
        (le_trans (natDegree_C_mul_le c b) (hbs b (List.mem_cons_self ..))))
      (fun P hP => hbs P (List.mem_cons_of_mem _ hP))

private lemma natDegree_rLin_le (d : ℕ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P.natDegree ≤ d) : (rLin cs bs).natDegree ≤ d :=
  natDegree_rLinAux_le d 0 cs bs (by simp) hbs

private lemma rLinAux_mem_space (V : Space ℝ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc ∈ V → (∀ P ∈ bs, P ∈ V) → rLinAux acc cs bs ∈ V
  | _acc, [], _, hacc, _ => hacc
  | _acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs =>
    rLinAux_mem_space V (acc + C c * b) cs bs
      (V.add_mem hacc (by rw [← Polynomial.smul_eq_C_mul]; exact V.smul_mem c (hbs b (List.mem_cons_self ..))))
      (fun P hP => hbs P (List.mem_cons_of_mem _ hP))

private lemma rLin_mem_space (V : Space ℝ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P ∈ V) : rLin cs bs ∈ V :=
  rLinAux_mem_space V 0 cs bs V.zero_mem hbs

private lemma c_mul_mem (V : Space ℝ) (c : ℝ) {p : ℝ[X]} (hp : p ∈ V) : C c * p ∈ V := by
  rw [← Polynomial.smul_eq_C_mul]; exact V.smul_mem c hp

/-! ### 1. Exact Real `H`-Chart Polynomial Map -/

noncomputable def hQ (z : VecN 55) : ℝ[X] := Qpoly (z 0)
noncomputable def hR (z : VecN 55) : ℝ[X] := Rpoly (z 1)
noncomputable def hH (z : VecN 55) : ℝ[X] := Hpoly (z 2) (z 3) (z 4) (z 5) (z 6)

noncomputable def hW (z : VecN 55) : List ℝ[X] := [hR z, hQ z, X ^ 2, X]
noncomputable def hV (z : VecN 55) : List ℝ[X] := [hH z, hR z, hQ z, X ^ 2, X]

noncomputable def hI (z : VecN 55) : ℝ[X] :=
  hH z + rLin [z 7, z 8, z 9, z 10] (hW z)

noncomputable def hJ (z : VecN 55) : ℝ[X] :=
  hR z + rLin [z 11, z 12, z 13] [hQ z, X ^ 2, X]

noncomputable def hT (z : VecN 55) : ℝ[X] := hI z * hJ z

noncomputable def hA (z : VecN 55) : ℝ[X] :=
  hT z + rLin [z 14, z 15, z 16, z 17, z 18] (hV z)

noncomputable def hF (z : VecN 55) : ℝ[X] :=
  rLin [z 19, z 20, z 21, z 22, z 23] (hV z)

noncomputable def hG (z : VecN 55) : ℝ[X] :=
  rLin [z 24, z 25, z 26, z 27, z 28] (hV z)

noncomputable def hL (z : VecN 55) : ℝ[X] :=
  hH z + rLin [z 29, z 30, z 31, z 32] (hW z)

noncomputable def hB (z : VecN 55) : ℝ[X] :=
  hA z * hA z - hF z * hF z + hL z * hL z - hG z * hG z

noncomputable def hD (z : VecN 55) : ℝ[X] :=
  hA z * hL z - hF z * hG z

noncomputable def hW2 (z : VecN 55) : List ℝ[X] :=
  [hT z, hH z, hR z, hQ z, X ^ 2, X]

noncomputable def hW3 (z : VecN 55) : List ℝ[X] :=
  [hD z, hT z, hH z, hR z, hQ z, X ^ 2, X]

noncomputable def hP (z : VecN 55) : ℝ[X] :=
  hB z + rLin [z 33, z 34, z 35, z 36, z 37, z 38, z 39] (hW3 z)

noncomputable def hQlast (z : VecN 55) : ℝ[X] :=
  hD z + rLin [z 40, z 41, z 42, z 43, z 44, z 45] (hW2 z)

noncomputable def hRead (z : VecN 55) : List ℝ[X] :=
  [hB z, hD z, hT z, hH z, hR z, hQ z, X ^ 2, X, 1]

noncomputable def eight55HPoly (z : VecN 55) : ℝ[X] :=
  hP z * hQlast z + rLin [z 46, z 47, z 48, z 49, z 50, z 51, z 52, z 53, z 54] (hRead z)

noncomputable def eight55HMap (z : VecN 55) : VecN 55 :=
  fun i => (eight55HPoly z).coeff i.val

/-! ### 2. Degree and Monicity -/

private lemma natDegree_hQ (z : VecN 55) : (hQ z).natDegree ≤ 4 := by
  unfold hQ Qpoly; compute_degree!
private lemma natDegree_hR (z : VecN 55) : (hR z).natDegree ≤ 5 := by
  unfold hR Rpoly; compute_degree!
private lemma natDegree_hH (z : VecN 55) : (hH z).natDegree ≤ 10 := by
  unfold hH Hpoly; compute_degree!
private lemma natDegree_hI (z : VecN 55) : (hI z).natDegree ≤ 10 := by
  unfold hI hW
  refine natDegree_add_le_of_degree_le (natDegree_hH z) (natDegree_rLin_le 10 _ _ ?_)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hJ (z : VecN 55) : (hJ z).natDegree ≤ 5 := by
  unfold hJ
  refine natDegree_add_le_of_degree_le (natDegree_hR z) (natDegree_rLin_le 5 _ _ ?_)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hT (z : VecN 55) : (hT z).natDegree ≤ 15 :=
  le_trans natDegree_mul_le (Nat.add_le_add (natDegree_hI z) (natDegree_hJ z))
private lemma natDegree_hV (z : VecN 55) : ∀ p ∈ hV z, p.natDegree ≤ 10 := by
  intro p hp; unfold hV at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact natDegree_hH z
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hA (z : VecN 55) : (hA z).natDegree ≤ 15 :=
  natDegree_add_le_of_degree_le (natDegree_hT z)
    (natDegree_rLin_le 15 _ _ fun p hp => le_trans (natDegree_hV z p hp) (by omega))
private lemma natDegree_hF (z : VecN 55) : (hF z).natDegree ≤ 10 :=
  natDegree_rLin_le 10 _ _ (natDegree_hV z)
private lemma natDegree_hG (z : VecN 55) : (hG z).natDegree ≤ 10 :=
  natDegree_rLin_le 10 _ _ (natDegree_hV z)
private lemma natDegree_hL (z : VecN 55) : (hL z).natDegree ≤ 10 := by
  unfold hL hW
  refine natDegree_add_le_of_degree_le (natDegree_hH z) (natDegree_rLin_le 10 _ _ ?_)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hB (z : VecN 55) : (hB z).natDegree ≤ 30 := by
  unfold hB
  have hAA : (hA z * hA z).natDegree ≤ 30 :=
    le_trans natDegree_mul_le (Nat.add_le_add (natDegree_hA z) (natDegree_hA z))
  have hFF : (hF z * hF z).natDegree ≤ 30 :=
    le_trans natDegree_mul_le (by have := natDegree_hF z; omega)
  have hLL : (hL z * hL z).natDegree ≤ 30 :=
    le_trans natDegree_mul_le (by have := natDegree_hL z; omega)
  have hGG : (hG z * hG z).natDegree ≤ 30 :=
    le_trans natDegree_mul_le (by have := natDegree_hG z; omega)
  exact natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (natDegree_sub_le_of_le hAA hFF) hLL) hGG
private lemma natDegree_hD (z : VecN 55) : (hD z).natDegree ≤ 25 := by
  unfold hD
  have hAL : (hA z * hL z).natDegree ≤ 25 :=
    le_trans natDegree_mul_le (Nat.add_le_add (natDegree_hA z) (natDegree_hL z))
  have hFG : (hF z * hG z).natDegree ≤ 25 :=
    le_trans natDegree_mul_le (by have := natDegree_hF z; have := natDegree_hG z; omega)
  exact natDegree_sub_le_of_le hAL hFG
private lemma natDegree_hW2 (z : VecN 55) : ∀ p ∈ hW2 z, p.natDegree ≤ 15 := by
  intro p hp; unfold hW2 at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact natDegree_hT z
  · exact le_trans (natDegree_hH z) (by omega)
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hP (z : VecN 55) : (hP z).natDegree ≤ 30 := by
  unfold hP hW3
  refine natDegree_add_le_of_degree_le (natDegree_hB z) (natDegree_rLin_le 30 _ _ ?_)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (natDegree_hD z) (by omega)
  · exact le_trans (natDegree_hT z) (by omega)
  · exact le_trans (natDegree_hH z) (by omega)
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
private lemma natDegree_hQlast (z : VecN 55) : (hQlast z).natDegree ≤ 25 :=
  natDegree_add_le_of_degree_le (natDegree_hD z)
    (natDegree_rLin_le 25 _ _ fun p hp => le_trans (natDegree_hW2 z p hp) (by omega))

theorem eight55HPoly_natDegree_le (z : VecN 55) : (eight55HPoly z).natDegree ≤ 55 := by
  unfold eight55HPoly hRead
  refine natDegree_add_le_of_degree_le
    (le_trans natDegree_mul_le (Nat.add_le_add (natDegree_hP z) (natDegree_hQlast z)))
    (natDegree_rLin_le 55 _ _ ?_)
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (natDegree_hB z) (by omega)
  · exact le_trans (natDegree_hD z) (by omega)
  · exact le_trans (natDegree_hT z) (by omega)
  · exact le_trans (natDegree_hH z) (by omega)
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
  · compute_degree!

private lemma coeff_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (h : p.natDegree < n) : p.coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt h

private lemma coeff_mul_top {p q : ℝ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ a by intro h1; apply hne; ext; exact h1; omega) with hlt | hgt
    · have : b < x.2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq this), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), zero_mul]
  · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

theorem eight55HPoly_coeff_55 (z : VecN 55) : (eight55HPoly z).coeff 55 = 1 := by
  have hH10 : (hH z).coeff 10 = 1 := by
    unfold hH Hpoly
    simp [coeff_C_mul, coeff_X_pow]
  have hR5 : (hR z).coeff 5 = 1 := by
    unfold hR Rpoly
    simp [coeff_C_mul, coeff_X_pow]
  have hI10 : (hI z).coeff 10 = 1 := by
    unfold hI hW
    rw [coeff_add, hH10, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 5 _ _ ?_) (by omega)), add_zero]
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact natDegree_hR z
    · exact le_trans (natDegree_hQ z) (by omega)
    · compute_degree!
    · compute_degree!
  have hJ5 : (hJ z).coeff 5 = 1 := by
    unfold hJ
    rw [coeff_add, hR5, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 4 _ _ ?_) (by omega)), add_zero]
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact natDegree_hQ z
    · compute_degree!
    · compute_degree!
  have hT15 : (hT z).coeff 15 = 1 := by
    unfold hT
    have := coeff_mul_top (natDegree_hI z) (natDegree_hJ z)
    rw [this, hI10, hJ5, one_mul]
  have hA15 : (hA z).coeff 15 = 1 := by
    unfold hA
    rw [coeff_add, hT15, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 10 _ _ (natDegree_hV z)) (by omega)), add_zero]
  have hL10 : (hL z).coeff 10 = 1 := by
    unfold hL hW
    rw [coeff_add, hH10, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 5 _ _ ?_) (by omega)), add_zero]
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact natDegree_hR z
    · exact le_trans (natDegree_hQ z) (by omega)
    · compute_degree!
    · compute_degree!
  have hB30 : (hB z).coeff 30 = 1 := by
    unfold hB
    have hAA : (hA z * hA z).coeff 30 = 1 := by
      rw [coeff_mul_top (natDegree_hA z) (natDegree_hA z), hA15, one_mul]
    have hFF : (hF z * hF z).coeff 30 = 0 :=
      coeff_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_hF z; omega))
    have hLL : (hL z * hL z).coeff 30 = 0 :=
      coeff_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_hL z; omega))
    have hGG : (hG z * hG z).coeff 30 = 0 :=
      coeff_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_hG z; omega))
    simp [hAA, hFF, hLL, hGG]
  have hD25 : (hD z).coeff 25 = 1 := by
    unfold hD
    have hAL : (hA z * hL z).coeff 25 = 1 := by
      rw [coeff_mul_top (natDegree_hA z) (natDegree_hL z), hA15, hL10, one_mul]
    have hFG : (hF z * hG z).coeff 25 = 0 :=
      coeff_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by have := natDegree_hF z; have := natDegree_hG z; omega))
    simp [hAL, hFG]
  have hP30 : (hP z).coeff 30 = 1 := by
    unfold hP hW3
    rw [coeff_add, hB30, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 25 _ _ ?_) (by omega)), add_zero]
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact natDegree_hD z
    · exact le_trans (natDegree_hT z) (by omega)
    · exact le_trans (natDegree_hH z) (by omega)
    · exact le_trans (natDegree_hR z) (by omega)
    · exact le_trans (natDegree_hQ z) (by omega)
    · compute_degree!
    · compute_degree!
  have hQ25 : (hQlast z).coeff 25 = 1 := by
    unfold hQlast
    rw [coeff_add, hD25, coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 15 _ _ (natDegree_hW2 z)) (by omega)), add_zero]
  unfold eight55HPoly hRead
  rw [coeff_add, coeff_mul_top (natDegree_hP z) (natDegree_hQlast z), hP30, hQ25, one_mul,
    coeff_of_natDegree_lt (lt_of_le_of_lt (natDegree_rLin_le 30 _ _ ?_) (by omega)), add_zero]
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natDegree_hB z
  · exact le_trans (natDegree_hD z) (by omega)
  · exact le_trans (natDegree_hT z) (by omega)
  · exact le_trans (natDegree_hH z) (by omega)
  · exact le_trans (natDegree_hR z) (by omega)
  · exact le_trans (natDegree_hQ z) (by omega)
  · compute_degree!
  · compute_degree!
  · compute_degree!

/-! ### 3. 8-Gate `Computes` Proof under `0 ≤ Hdisc` -/

theorem eight55HPoly_computes (z : VecN 55)
    (hdisc : 0 ≤ Hdisc (z 0) (z 1) (z 2) (z 3)) :
    Computes (inputs ℝ) 8 (eight55HPoly z) := by
  obtain ⟨u, v, b, d, c, e, hHfac⟩ :=
    (H_real_factorization_iff (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)).mpr hdisc
  set t := z 0; set a := z 1
  set S : ℝ[X] := X ^ 2
  set Q0 : ℝ[X] := hQ z
  set R0 : ℝ[X] := hR z
  set H0 : ℝ[X] := hH z
  set F1 : ℝ[X] := R0 + C u * Q0 + C b * S + C c * X
  set F2 : ℝ[X] := R0 + C v * Q0 + C d * S + C e * X
  set P0 : ℝ[X] := F1 * F2
  set T0 : ℝ[X] := hT z
  set A0 : ℝ[X] := hA z
  set F0 : ℝ[X] := hF z
  set G0 : ℝ[X] := hG z
  set L0 : ℝ[X] := hL z
  set U1 : ℝ[X] := (A0 + L0 + F0 + G0) * (A0 + L0 - F0 - G0)
  set U2 : ℝ[X] := (A0 - L0 + F0 - G0) * (A0 - L0 - F0 + G0)
  set Last0 : ℝ[X] := hP z * hQlast z
  set V0 : Space ℝ := inputs ℝ
  have h1_0 : (1 : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  have hX_0 : (X : ℝ[X]) ∈ V0 := Submodule.subset_span (by simp)
  -- Gate 1: S = X * X
  set V1 : Space ℝ := V0 ⊔ Submodule.span ℝ {S}
  have h1_1 : (1 : ℝ[X]) ∈ V1 := Submodule.mem_sup_left h1_0
  have hX_1 : (X : ℝ[X]) ∈ V1 := Submodule.mem_sup_left hX_0
  have hS_1 : S ∈ V1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- Gate 2: Q0 = S * (S + t X)
  have hQ_eq : Q0 = S * (S + C t * X) := by
    change Qpoly t = X ^ 2 * (X ^ 2 + C t * X)
    unfold Qpoly; ring
  have hQ_rhs_1 : S + C t * X ∈ V1 :=
    V1.add_mem hS_1 (c_mul_mem V1 t hX_1)
  set V2 : Space ℝ := V1 ⊔ Submodule.span ℝ {Q0}
  have h1_2 : (1 : ℝ[X]) ∈ V2 := Submodule.mem_sup_left h1_1
  have hX_2 : (X : ℝ[X]) ∈ V2 := Submodule.mem_sup_left hX_1
  have hS_2 : S ∈ V2 := Submodule.mem_sup_left hS_1
  have hQ_2 : Q0 ∈ V2 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- Gate 3: Rraw = (Q0 + (a + t^2) S) * X; R0 = Rraw - t Q0
  set Rraw : ℝ[X] := (Q0 + C (a + t ^ 2) * S) * X
  have hR_lhs_2 : Q0 + C (a + t ^ 2) * S ∈ V2 :=
    V2.add_mem hQ_2 (c_mul_mem V2 (a + t ^ 2) hS_2)
  set V3 : Space ℝ := V2 ⊔ Submodule.span ℝ {Rraw}
  have h1_3 : (1 : ℝ[X]) ∈ V3 := Submodule.mem_sup_left h1_2
  have hX_3 : (X : ℝ[X]) ∈ V3 := Submodule.mem_sup_left hX_2
  have hS_3 : S ∈ V3 := Submodule.mem_sup_left hS_2
  have hQ_3 : Q0 ∈ V3 := Submodule.mem_sup_left hQ_2
  have hRraw_3 : Rraw ∈ V3 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hR_eq : R0 = Rraw - C t * Q0 := by
    change Rpoly a = (Qpoly t + C (a + t ^ 2) * X ^ 2) * X - C t * Qpoly t
    unfold Rpoly Qpoly; simp only [map_add, map_pow]; ring
  have hR_3 : R0 ∈ V3 := by
    rw [hR_eq]; exact V3.sub_mem hRraw_3 (c_mul_mem V3 t hQ_3)
  -- Gate 4: P0 = F1 * F2; H0 = reduceOldH t a P0 ∈ V4
  have hF1_3 : F1 ∈ V3 :=
    V3.add_mem (V3.add_mem (V3.add_mem hR_3 (c_mul_mem V3 u hQ_3)) (c_mul_mem V3 b hS_3))
      (c_mul_mem V3 c hX_3)
  have hF2_3 : F2 ∈ V3 :=
    V3.add_mem (V3.add_mem (V3.add_mem hR_3 (c_mul_mem V3 v hQ_3)) (c_mul_mem V3 d hS_3))
      (c_mul_mem V3 e hX_3)
  set V4 : Space ℝ := V3 ⊔ Submodule.span ℝ {P0}
  have h1_4 : (1 : ℝ[X]) ∈ V4 := Submodule.mem_sup_left h1_3
  have hX_4 : (X : ℝ[X]) ∈ V4 := Submodule.mem_sup_left hX_3
  have hS_4 : S ∈ V4 := Submodule.mem_sup_left hS_3
  have hQ_4 : Q0 ∈ V4 := Submodule.mem_sup_left hQ_3
  have hR_4 : R0 ∈ V4 := Submodule.mem_sup_left hR_3
  have hP0_4 : P0 ∈ V4 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hH_4 : H0 ∈ V4 := by
    have hH_eq : H0 = P0 - C (P0.coeff 5) * R0 - C (P0.coeff 4) * Q0 -
        C (P0.coeff 2) * S - C (P0.coeff 1) * X := by
      have := hHfac.symm
      unfold reduceOldH at this
      exact this
    rw [hH_eq]
    exact V4.sub_mem (V4.sub_mem (V4.sub_mem (V4.sub_mem hP0_4
      (c_mul_mem V4 _ hR_4)) (c_mul_mem V4 _ hQ_4)) (c_mul_mem V4 _ hS_4)) (c_mul_mem V4 _ hX_4)
  -- Gate 5: T0 = hI z * hJ z
  have hW_4 : ∀ p ∈ hW z, p ∈ V4 := by
    intro p hp; unfold hW at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hI_4 : hI z ∈ V4 := V4.add_mem hH_4 (rLin_mem_space V4 _ _ hW_4)
  have hJ_4 : hJ z ∈ V4 := by
    refine V4.add_mem hR_4 (rLin_mem_space V4 _ _ ?_)
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  set V5 : Space ℝ := V4 ⊔ Submodule.span ℝ {T0}
  have h1_5 : (1 : ℝ[X]) ∈ V5 := Submodule.mem_sup_left h1_4
  have hX_5 : (X : ℝ[X]) ∈ V5 := Submodule.mem_sup_left hX_4
  have hS_5 : S ∈ V5 := Submodule.mem_sup_left hS_4
  have hQ_5 : Q0 ∈ V5 := Submodule.mem_sup_left hQ_4
  have hR_5 : R0 ∈ V5 := Submodule.mem_sup_left hR_4
  have hH_5 : H0 ∈ V5 := Submodule.mem_sup_left hH_4
  have hT_5 : T0 ∈ V5 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hV_5 : ∀ p ∈ hV z, p ∈ V5 := by
    intro p hp; unfold hV at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hW_5 : ∀ p ∈ hW z, p ∈ V5 := by
    intro p hp; unfold hW at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hA_5 : A0 ∈ V5 := V5.add_mem hT_5 (rLin_mem_space V5 _ _ hV_5)
  have hF_5 : F0 ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hG_5 : G0 ∈ V5 := rLin_mem_space V5 _ _ hV_5
  have hL_5 : L0 ∈ V5 := V5.add_mem hH_5 (rLin_mem_space V5 _ _ hW_5)
  -- Gates 6 & 7: U1 and U2
  have hU1_lhs : A0 + L0 + F0 + G0 ∈ V5 := V5.add_mem (V5.add_mem (V5.add_mem hA_5 hL_5) hF_5) hG_5
  have hU1_rhs : A0 + L0 - F0 - G0 ∈ V5 := V5.sub_mem (V5.sub_mem (V5.add_mem hA_5 hL_5) hF_5) hG_5
  set V6 : Space ℝ := V5 ⊔ Submodule.span ℝ {U1}
  have hA_6 : A0 ∈ V6 := Submodule.mem_sup_left hA_5
  have hF_6 : F0 ∈ V6 := Submodule.mem_sup_left hF_5
  have hG_6 : G0 ∈ V6 := Submodule.mem_sup_left hG_5
  have hL_6 : L0 ∈ V6 := Submodule.mem_sup_left hL_5
  have hU2_lhs : A0 - L0 + F0 - G0 ∈ V6 := V6.sub_mem (V6.add_mem (V6.sub_mem hA_6 hL_6) hF_6) hG_6
  have hU2_rhs : A0 - L0 - F0 + G0 ∈ V6 := V6.add_mem (V6.sub_mem (V6.sub_mem hA_6 hL_6) hF_6) hG_6
  set V7 : Space ℝ := V6 ⊔ Submodule.span ℝ {U2}
  have h1_7 : (1 : ℝ[X]) ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left h1_5)
  have hX_7 : (X : ℝ[X]) ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hX_5)
  have hS_7 : S ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hS_5)
  have hQ_7 : Q0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hQ_5)
  have hR_7 : R0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hR_5)
  have hH_7 : H0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hH_5)
  have hT_7 : T0 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_left hT_5)
  have hU1_7 : U1 ∈ V7 := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hU2_7 : U2 ∈ V7 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hB_7 : hB z ∈ V7 := by
    have hBeq : hB z = C (1 / 2 : ℝ) * (U1 + U2) := by
      change A0 * A0 - F0 * F0 + L0 * L0 - G0 * G0 =
        C (1 / 2 : ℝ) * ((A0 + L0 + F0 + G0) * (A0 + L0 - F0 - G0) +
          (A0 - L0 + F0 - G0) * (A0 - L0 - F0 + G0))
      have h2 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by
        rw [← C_ofNat, ← map_mul]; norm_num
      calc A0 * A0 - F0 * F0 + L0 * L0 - G0 * G0
          = 1 * (A0 * A0 - F0 * F0 + L0 * L0 - G0 * G0) := by ring
        _ = (C (1 / 2 : ℝ) * 2) * (A0 * A0 - F0 * F0 + L0 * L0 - G0 * G0) := by rw [h2]
        _ = C (1 / 2 : ℝ) * ((A0 + L0 + F0 + G0) * (A0 + L0 - F0 - G0) +
            (A0 - L0 + F0 - G0) * (A0 - L0 - F0 + G0)) := by ring
    rw [hBeq]; exact c_mul_mem V7 (1 / 2) (V7.add_mem hU1_7 hU2_7)
  have hD_7 : hD z ∈ V7 := by
    have hDeq : hD z = C (1 / 4 : ℝ) * (U1 - U2) := by
      change A0 * L0 - F0 * G0 =
        C (1 / 4 : ℝ) * ((A0 + L0 + F0 + G0) * (A0 + L0 - F0 - G0) -
          (A0 - L0 + F0 - G0) * (A0 - L0 - F0 + G0))
      have h4 : (C (1 / 4 : ℝ) : ℝ[X]) * 4 = 1 := by
        rw [← C_ofNat, ← map_mul]; norm_num
      calc A0 * L0 - F0 * G0
          = 1 * (A0 * L0 - F0 * G0) := by ring
        _ = (C (1 / 4 : ℝ) * 4) * (A0 * L0 - F0 * G0) := by rw [h4]
        _ = C (1 / 4 : ℝ) * ((A0 + L0 + F0 + G0) * (A0 + L0 - F0 - G0) -
            (A0 - L0 + F0 - G0) * (A0 - L0 - F0 + G0)) := by ring
    rw [hDeq]; exact c_mul_mem V7 (1 / 4) (V7.sub_mem hU1_7 hU2_7)
  -- Gate 8: Last0 = hP z * hQlast z
  have hP_7 : hP z ∈ V7 := by
    refine V7.add_mem hB_7 (rLin_mem_space V7 _ _ ?_)
    intro p hp; unfold hW3 at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hQlast_7 : hQlast z ∈ V7 := by
    refine V7.add_mem hD_7 (rLin_mem_space V7 _ _ ?_)
    intro p hp; unfold hW2 at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  set V8 : Space ℝ := V7 ⊔ Submodule.span ℝ {Last0}
  have hout_8 : eight55HPoly z ∈ V8 := by
    refine V8.add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (rLin_mem_space V8 _ _ ?_)
    intro p hp; unfold hRead at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Submodule.mem_sup_left ‹_›
  -- Assemble all 8 gates
  refine Computes.gate (f := X) (g := X) hX_0 hX_0 ?_
  have hS_eq : X * X = S := by simp [S, sq]
  rw [hS_eq]
  refine Computes.gate (f := S) (g := S + C t * X) hS_1 hQ_rhs_1 ?_
  rw [← hQ_eq]
  refine Computes.gate (f := Q0 + C (a + t ^ 2) * S) (g := X) hR_lhs_2 hX_2 ?_
  refine Computes.gate (f := F1) (g := F2) hF1_3 hF2_3 ?_
  refine Computes.gate (f := hI z) (g := hJ z) hI_4 hJ_4 ?_
  refine Computes.gate (f := A0 + L0 + F0 + G0) (g := A0 + L0 - F0 - G0) hU1_lhs hU1_rhs ?_
  refine Computes.gate (f := A0 - L0 + F0 - G0) (g := A0 - L0 - F0 + G0) hU2_lhs hU2_rhs ?_
  refine Computes.gate (f := hP z) (g := hQlast z) hP_7 hQlast_7 ?_
  exact Computes.finish hout_8

/-! ### 4. Analyticity of `eight55HMap` -/

theorem eight55HMap_analyticAt (z : VecN 55) : AnalyticAt ℝ eight55HMap z := by
  have hcoord : ∀ j : Fin 55, AnalyticAt ℝ (fun w : VecN 55 => w j) z :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 55 => ℝ) j).analyticAt z
  have hXpow : ∀ m : ℕ, PolyAnalyticAt 55 (fun _ : VecN 55 => (X : ℝ[X]) ^ m) z :=
    fun m => polyAnalyticAt_const _ _
  have hQ_a : PolyAnalyticAt 55 hQ z :=
    polyAnalyticAt_add (hXpow 4) (polyAnalyticAt_C_mul (hcoord 0) (hXpow 3))
  have hR_a : PolyAnalyticAt 55 hR z :=
    polyAnalyticAt_add (hXpow 5) (polyAnalyticAt_C_mul (hcoord 1) (hXpow 3))
  have hH_a : PolyAnalyticAt 55 hH z := by
    unfold hH Hpoly
    exact polyAnalyticAt_add
      (polyAnalyticAt_add
        (polyAnalyticAt_add
          (polyAnalyticAt_add
            (polyAnalyticAt_add (hXpow 10) (polyAnalyticAt_C_mul (hcoord 2) (hXpow 9)))
            (polyAnalyticAt_C_mul (hcoord 3) (hXpow 8)))
          (polyAnalyticAt_C_mul (hcoord 4) (hXpow 7)))
        (polyAnalyticAt_C_mul (hcoord 5) (hXpow 6)))
      (polyAnalyticAt_C_mul (hcoord 6) (hXpow 3))
  have hW_a : ∀ P ∈ ([hR, hQ, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hR_a
    · exact hQ_a
    · exact hXpow 2
    · simpa using hXpow 1
  have hV_a : ∀ P ∈ ([hH, hR, hQ, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | hrest
    · exact hH_a
    · exact hW_a P (by simpa using hrest)
  have hI_a : PolyAnalyticAt 55 hI z :=
    polyAnalyticAt_add hH_a (polyAnalyticAt_rLin
      [fun w => w 7, fun w => w 8, fun w => w 9, fun w => w 10]
      [hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW_a)
  have hJ_a : PolyAnalyticAt 55 hJ z :=
    polyAnalyticAt_add hR_a (polyAnalyticAt_rLin
      [fun w => w 11, fun w => w 12, fun w => w 13]
      [hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> exact hcoord _)
      (by intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl | rfl; exact hQ_a; exact hXpow 2; simpa using hXpow 1))
  have hT_a : PolyAnalyticAt 55 hT z := polyAnalyticAt_mul hI_a hJ_a
  have hA_a : PolyAnalyticAt 55 hA z :=
    polyAnalyticAt_add hT_a (polyAnalyticAt_rLin
      [fun w => w 14, fun w => w 15, fun w => w 16, fun w => w 17, fun w => w 18]
      [hH, hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a)
  have hF_a : PolyAnalyticAt 55 hF z :=
    polyAnalyticAt_rLin
      [fun w => w 19, fun w => w 20, fun w => w 21, fun w => w 22, fun w => w 23]
      [hH, hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a
  have hG_a : PolyAnalyticAt 55 hG z :=
    polyAnalyticAt_rLin
      [fun w => w 24, fun w => w 25, fun w => w 26, fun w => w 27, fun w => w 28]
      [hH, hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a
  have hL_a : PolyAnalyticAt 55 hL z :=
    polyAnalyticAt_add hH_a (polyAnalyticAt_rLin
      [fun w => w 29, fun w => w 30, fun w => w 31, fun w => w 32]
      [hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW_a)
  have hB_a : PolyAnalyticAt 55 hB z :=
    polyAnalyticAt_sub (polyAnalyticAt_add (polyAnalyticAt_sub (polyAnalyticAt_mul hA_a hA_a)
      (polyAnalyticAt_mul hF_a hF_a)) (polyAnalyticAt_mul hL_a hL_a)) (polyAnalyticAt_mul hG_a hG_a)
  have hD_a : PolyAnalyticAt 55 hD z :=
    polyAnalyticAt_sub (polyAnalyticAt_mul hA_a hL_a) (polyAnalyticAt_mul hF_a hG_a)
  have hW2_a : ∀ P ∈ ([hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | hrest
    · exact hT_a
    · exact hV_a P (by simpa using hrest)
  have hW3_a : ∀ P ∈ ([hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | hrest
    · exact hD_a
    · exact hW2_a P (by simpa using hrest)
  have hP_a : PolyAnalyticAt 55 hP z :=
    polyAnalyticAt_add hB_a (polyAnalyticAt_rLin
      [fun w => w 33, fun w => w 34, fun w => w 35, fun w => w 36, fun w => w 37, fun w => w 38, fun w => w 39]
      [hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW3_a)
  have hQlast_a : PolyAnalyticAt 55 hQlast z :=
    polyAnalyticAt_add hD_a (polyAnalyticAt_rLin
      [fun w => w 40, fun w => w 41, fun w => w 42, fun w => w 43, fun w => w 44, fun w => w 45]
      [hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW2_a)
  have hRead_a : ∀ P ∈ ([hB, hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X, fun _ => 1] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB_a
    · exact hD_a
    · exact hT_a
    · exact hH_a
    · exact hR_a
    · exact hQ_a
    · exact hXpow 2
    · simpa using hXpow 1
    · exact polyAnalyticAt_const _ _
  have hout_a : PolyAnalyticAt 55 eight55HPoly z :=
    polyAnalyticAt_add (polyAnalyticAt_mul hP_a hQlast_a) (polyAnalyticAt_rLin
      [fun w => w 46, fun w => w 47, fun w => w 48, fun w => w 49, fun w => w 50, fun w => w 51, fun w => w 52, fun w => w 53, fun w => w 54]
      [hB, hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X, fun _ => 1]
      (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hRead_a)
  exact analyticAt_pi_iff.mpr fun i => hout_a i.val

/-! ### 5. Computable `B224` Forward Evaluator, Jacobian & Discriminant Bound -/

structure HBallPart1 where
  Q0 : List B224
  R0 : List B224
  H0 : List B224
  I0 : List B224
  J0 : List B224
  T0 : List B224
  A0 : List B224
  F0 : List B224
  G0 : List B224
  L0 : List B224
  deriving DecidableEq

structure HBallPart2 where
  B0 : List B224
  D0 : List B224
  P0 : List B224
  Qlast : List B224
  out : List B224
  deriving DecidableEq

def evalHBallPart1 (zs : List B224) : HBallPart1 :=
  let g (k : ℕ) : B224 := zs.getD k bZero
  let Q0 := pAdd (pPower 4) (pScale (g 0) (pPower 3))
  let R0 := pAdd (pPower 5) (pScale (g 1) (pPower 3))
  let H0 := pAdd (pPower 10)
    (bLin [g 2, g 3, g 4, g 5, g 6] [pPower 9, pPower 8, pPower 7, pPower 6, pPower 3])
  let W := [R0, Q0, pPower 2, pPower 1]
  let V := [H0, R0, Q0, pPower 2, pPower 1]
  let I0 := pAdd H0 (bLin [g 7, g 8, g 9, g 10] W)
  let J0 := pAdd R0 (bLin [g 11, g 12, g 13] [Q0, pPower 2, pPower 1])
  let T0 := pMul I0 J0
  let A0 := pAdd T0 (bLin [g 14, g 15, g 16, g 17, g 18] V)
  let F0 := bLin [g 19, g 20, g 21, g 22, g 23] V
  let G0 := bLin [g 24, g 25, g 26, g 27, g 28] V
  let L0 := pAdd H0 (bLin [g 29, g 30, g 31, g 32] W)
  ⟨Q0, R0, H0, I0, J0, T0, A0, F0, G0, L0⟩

def evalHBallPart2 (zs : List B224) (p1 : HBallPart1) : HBallPart2 :=
  let g (k : ℕ) : B224 := zs.getD k bZero
  let B0 := pSub (pAdd (pSub (pMul p1.A0 p1.A0) (pMul p1.F0 p1.F0))
    (pMul p1.L0 p1.L0)) (pMul p1.G0 p1.G0)
  let D0 := pSub (pMul p1.A0 p1.L0) (pMul p1.F0 p1.G0)
  let W2 := [p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1]
  let W3 := [D0, p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1]
  let P0 := pAdd B0 (bLin [g 33, g 34, g 35, g 36, g 37, g 38, g 39] W3)
  let Qlast := pAdd D0 (bLin [g 40, g 41, g 42, g 43, g 44, g 45] W2)
  let read := [B0, D0, p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1, pPower 0]
  let out := pAdd (pMul P0 Qlast)
    (bLin [g 46, g 47, g 48, g 49, g 50, g 51, g 52, g 53, g 54] read)
  ⟨B0, D0, P0, Qlast, out⟩

def evalHJacCol (zs : List B224) (p1 : HBallPart1) (p2 : HBallPart2) (k : ℕ) : List B224 :=
  let g (i : ℕ) : B224 := zs.getD i bZero
  let dz (i : ℕ) : B224 := if i == k then bOne else bZero
  let dQ0 := pScale (dz 0) (pPower 3)
  let dR0 := pScale (dz 1) (pPower 3)
  let dH0 := bLin [dz 2, dz 3, dz 4, dz 5, dz 6] [pPower 9, pPower 8, pPower 7, pPower 6, pPower 3]
  let W := [p1.R0, p1.Q0, pPower 2, pPower 1]
  let dW := [dR0, dQ0, [], []]
  let V := [p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1]
  let dV := [dH0, dR0, dQ0, [], []]
  let dI0 := pAdd dH0 (dbLin [g 7, g 8, g 9, g 10] [dz 7, dz 8, dz 9, dz 10] W dW)
  let dJ0 := pAdd dR0 (dbLin [g 11, g 12, g 13] [dz 11, dz 12, dz 13] [p1.Q0, pPower 2, pPower 1] [dQ0, [], []])
  let dT0 := pAdd (pMul dI0 p1.J0) (pMul p1.I0 dJ0)
  let dA0 := pAdd dT0 (dbLin [g 14, g 15, g 16, g 17, g 18] [dz 14, dz 15, dz 16, dz 17, dz 18] V dV)
  let dF0 := dbLin [g 19, g 20, g 21, g 22, g 23] [dz 19, dz 20, dz 21, dz 22, dz 23] V dV
  let dG0 := dbLin [g 24, g 25, g 26, g 27, g 28] [dz 24, dz 25, dz 26, dz 27, dz 28] V dV
  let dL0 := pAdd dH0 (dbLin [g 29, g 30, g 31, g 32] [dz 29, dz 30, dz 31, dz 32] W dW)
  let dB0 := pSub (pAdd (pSub (pAdd (pMul dA0 p1.A0) (pMul p1.A0 dA0))
    (pAdd (pMul dF0 p1.F0) (pMul p1.F0 dF0)))
    (pAdd (pMul dL0 p1.L0) (pMul p1.L0 dL0)))
    (pAdd (pMul dG0 p1.G0) (pMul p1.G0 dG0))
  let dD0 := pSub (pAdd (pMul dA0 p1.L0) (pMul p1.A0 dL0))
    (pAdd (pMul dF0 p1.G0) (pMul p1.F0 dG0))
  let W2 := [p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1]
  let dW2 := [dT0, dH0, dR0, dQ0, [], []]
  let W3 := [p2.D0, p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1]
  let dW3 := [dD0, dT0, dH0, dR0, dQ0, [], []]
  let dP0 := pAdd dB0 (dbLin [g 33, g 34, g 35, g 36, g 37, g 38, g 39]
    [dz 33, dz 34, dz 35, dz 36, dz 37, dz 38, dz 39] W3 dW3)
  let dQlast := pAdd dD0 (dbLin [g 40, g 41, g 42, g 43, g 44, g 45]
    [dz 40, dz 41, dz 42, dz 43, dz 44, dz 45] W2 dW2)
  let read := [p2.B0, p2.D0, p1.T0, p1.H0, p1.R0, p1.Q0, pPower 2, pPower 1, pPower 0]
  let dread := [dB0, dD0, dT0, dH0, dR0, dQ0, [], [], []]
  let dout := pAdd (pAdd (pMul dP0 p2.Qlast) (pMul p2.P0 dQlast))
    (dbLin [g 46, g 47, g 48, g 49, g 50, g 51, g 52, g 53, g 54]
      [dz 46, dz 47, dz 48, dz 49, dz 50, dz 51, dz 52, dz 53, dz 54] read dread)
  (List.range 55).map (fun i => pGet dout i)

def evalHDiscBall (zs : List B224) : B224 :=
  let g (i : ℕ) : B224 := zs.getD i bZero
  let t := g 0; let a := g 1; let h9 := g 2; let h8 := g 3
  let b4 : B224 := ⟨4 * U224, 0⟩
  let b8 : B224 := ⟨8 * U224, 0⟩
  bSub (bAdd (bAdd (bMul b4 (bMul t h9)) (bMul b8 a)) (bMul h9 h9)) (bMul b4 h8)

theorem evalHDiscBall_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) :
    (evalHDiscBall zs).Mem (Hdisc (z 0) (z 1) (z 2) (z 3)) := by
  have hb4 : (⟨4 * U224, 0⟩ : B224).Mem (4 : ℝ) := by
    unfold B224.Mem; simp [U224R, U224]; norm_num
  have hb8 : (⟨8 * U224, 0⟩ : B224).Mem (8 : ℝ) := by
    unfold B224.Mem; simp [U224R, U224]; norm_num
  have heq : Hdisc (z 0) (z 1) (z 2) (z 3) =
      4 * (z 0 * z 2) + 8 * z 1 + z 2 * z 2 - 4 * z 3 := by
    unfold Hdisc; ring
  rw [heq]
  exact bSub_mem (bAdd_mem (bAdd_mem (bMul_mem hb4 (bMul_mem (hzs 0) (hzs 2)))
    (bMul_mem hb8 (hzs 1))) (bMul_mem (hzs 2) (hzs 2))) (bMul_mem hb4 (hzs 3))

/-! ### 6. Soundness of `evalHBallPart1`, `evalHBallPart2`, `evalHJacCol` -/

structure HPart1Mem (z : VecN 55) (p1 : HBallPart1) : Prop where
  Q0 : PolyMem (hQ z) p1.Q0
  R0 : PolyMem (hR z) p1.R0
  H0 : PolyMem (hH z) p1.H0
  I0 : PolyMem (hI z) p1.I0
  J0 : PolyMem (hJ z) p1.J0
  T0 : PolyMem (hT z) p1.T0
  A0 : PolyMem (hA z) p1.A0
  F0 : PolyMem (hF z) p1.F0
  G0 : PolyMem (hG z) p1.G0
  L0 : PolyMem (hL z) p1.L0

structure HPart2Mem (z : VecN 55) (p2 : HBallPart2) : Prop where
  B0 : PolyMem (hB z) p2.B0
  D0 : PolyMem (hD z) p2.D0
  P0 : PolyMem (hP z) p2.P0
  Qlast : PolyMem (hQlast z) p2.Qlast
  out : PolyMem (eight55HPoly z) p2.out

theorem evalHBallPart1_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) :
    HPart1Mem z (evalHBallPart1 zs) := by
  dsimp only [evalHBallPart1]
  have hQ0 : PolyMem (hQ z) (pAdd (pPower 4) (pScale (zs.getD 0 bZero) (pPower 3))) :=
    polyMem_add (polyMem_power 4) (polyMem_scale (hzs 0) (polyMem_power 3))
  have hR0 : PolyMem (hR z) (pAdd (pPower 5) (pScale (zs.getD 1 bZero) (pPower 3))) :=
    polyMem_add (polyMem_power 5) (polyMem_scale (hzs 1) (polyMem_power 3))
  have hH0 : PolyMem (hH z) (pAdd (pPower 10)
      (bLin [zs.getD 2 bZero, zs.getD 3 bZero, zs.getD 4 bZero, zs.getD 5 bZero, zs.getD 6 bZero]
        [pPower 9, pPower 8, pPower 7, pPower 6, pPower 3])) := by
    have hHeq : hH z = X ^ 10 + rLin [z 2, z 3, z 4, z 5, z 6] [X ^ 9, X ^ 8, X ^ 7, X ^ 6, X ^ 3] := by
      simp [hH, Hpoly, rLin, rLinAux]; ring
    rw [hHeq]
    exact polyMem_add (polyMem_power 10) (polyMem_bLin
      (List.Forall₂.cons (hzs 2) (List.Forall₂.cons (hzs 3) (List.Forall₂.cons (hzs 4) (List.Forall₂.cons (hzs 5) (List.Forall₂.cons (hzs 6) List.Forall₂.nil)))))
      (List.Forall₂.cons (polyMem_power 9) (List.Forall₂.cons (polyMem_power 8) (List.Forall₂.cons (polyMem_power 7) (List.Forall₂.cons (polyMem_power 6) (List.Forall₂.cons (polyMem_power 3) List.Forall₂.nil))))))
  have hWm := List.Forall₂.cons hR0 (List.Forall₂.cons hQ0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) List.Forall₂.nil)))
  have hVm := List.Forall₂.cons hH0 hWm
  have hI0 : PolyMem (hI z) _ := polyMem_add hH0 (polyMem_bLin
    (List.Forall₂.cons (hzs 7) (List.Forall₂.cons (hzs 8) (List.Forall₂.cons (hzs 9) (List.Forall₂.cons (hzs 10) List.Forall₂.nil)))) hWm)
  have hJ0 : PolyMem (hJ z) _ := polyMem_add hR0 (polyMem_bLin
    (List.Forall₂.cons (hzs 11) (List.Forall₂.cons (hzs 12) (List.Forall₂.cons (hzs 13) List.Forall₂.nil)))
    (List.Forall₂.cons hQ0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) List.Forall₂.nil))))
  have hT0 : PolyMem (hT z) _ := polyMem_mul hI0 hJ0
  have hA0 : PolyMem (hA z) _ := polyMem_add hT0 (polyMem_bLin
    (List.Forall₂.cons (hzs 14) (List.Forall₂.cons (hzs 15) (List.Forall₂.cons (hzs 16) (List.Forall₂.cons (hzs 17) (List.Forall₂.cons (hzs 18) List.Forall₂.nil))))) hVm)
  have hF0 : PolyMem (hF z) _ := polyMem_bLin
    (List.Forall₂.cons (hzs 19) (List.Forall₂.cons (hzs 20) (List.Forall₂.cons (hzs 21) (List.Forall₂.cons (hzs 22) (List.Forall₂.cons (hzs 23) List.Forall₂.nil))))) hVm
  have hG0 : PolyMem (hG z) _ := polyMem_bLin
    (List.Forall₂.cons (hzs 24) (List.Forall₂.cons (hzs 25) (List.Forall₂.cons (hzs 26) (List.Forall₂.cons (hzs 27) (List.Forall₂.cons (hzs 28) List.Forall₂.nil))))) hVm
  have hL0 : PolyMem (hL z) _ := polyMem_add hH0 (polyMem_bLin
    (List.Forall₂.cons (hzs 29) (List.Forall₂.cons (hzs 30) (List.Forall₂.cons (hzs 31) (List.Forall₂.cons (hzs 32) List.Forall₂.nil)))) hWm)
  exact ⟨hQ0, hR0, hH0, hI0, hJ0, hT0, hA0, hF0, hG0, hL0⟩

theorem evalHBallPart2_sound {z : VecN 55} {zs : List B224} {p1 : HBallPart1}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i))
    (hp1 : HPart1Mem z p1) :
    HPart2Mem z (evalHBallPart2 zs p1) := by
  dsimp only [evalHBallPart2]
  have hB0 : PolyMem (hB z) _ :=
    polyMem_sub (polyMem_add (polyMem_sub (polyMem_mul hp1.A0 hp1.A0) (polyMem_mul hp1.F0 hp1.F0))
      (polyMem_mul hp1.L0 hp1.L0)) (polyMem_mul hp1.G0 hp1.G0)
  have hD0 : PolyMem (hD z) _ :=
    polyMem_sub (polyMem_mul hp1.A0 hp1.L0) (polyMem_mul hp1.F0 hp1.G0)
  have hW2m := List.Forall₂.cons hp1.T0 (List.Forall₂.cons hp1.H0 (List.Forall₂.cons hp1.R0 (List.Forall₂.cons hp1.Q0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) List.Forall₂.nil)))))
  have hW3m := List.Forall₂.cons hD0 hW2m
  have hP0 : PolyMem (hP z) _ := polyMem_add hB0 (polyMem_bLin
    (List.Forall₂.cons (hzs 33) (List.Forall₂.cons (hzs 34) (List.Forall₂.cons (hzs 35) (List.Forall₂.cons (hzs 36) (List.Forall₂.cons (hzs 37) (List.Forall₂.cons (hzs 38) (List.Forall₂.cons (hzs 39) List.Forall₂.nil))))))) hW3m)
  have hQlast : PolyMem (hQlast z) _ := polyMem_add hD0 (polyMem_bLin
    (List.Forall₂.cons (hzs 40) (List.Forall₂.cons (hzs 41) (List.Forall₂.cons (hzs 42) (List.Forall₂.cons (hzs 43) (List.Forall₂.cons (hzs 44) (List.Forall₂.cons (hzs 45) List.Forall₂.nil)))))) hW2m)
  have hReadm := List.Forall₂.cons hB0 (List.Forall₂.cons hD0 (List.Forall₂.cons hp1.T0 (List.Forall₂.cons hp1.H0 (List.Forall₂.cons hp1.R0 (List.Forall₂.cons hp1.Q0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) (List.Forall₂.cons (by simpa using polyMem_power 0) List.Forall₂.nil))))))))
  have hout : PolyMem (eight55HPoly z) _ := polyMem_add (polyMem_mul hP0 hQlast) (polyMem_bLin
    (List.Forall₂.cons (hzs 46) (List.Forall₂.cons (hzs 47) (List.Forall₂.cons (hzs 48) (List.Forall₂.cons (hzs 49) (List.Forall₂.cons (hzs 50) (List.Forall₂.cons (hzs 51) (List.Forall₂.cons (hzs 52) (List.Forall₂.cons (hzs 53) (List.Forall₂.cons (hzs 54) List.Forall₂.nil))))))))) hReadm)
  exact ⟨hB0, hD0, hP0, hQlast, hout⟩

theorem evalHJacCol_sound {z : VecN 55} {zs : List B224} {p1 : HBallPart1} {p2 : HBallPart2}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i))
    (hp1 : HPart1Mem z p1) (hp2 : HPart2Mem z p2)
    (k p : Fin 55) :
    ((evalHJacCol zs p1 p2 k.val).getD p.val bZero).Mem
      (fderiv ℝ eight55HMap z (Pi.single k 1) p) := by
  let δ : Fin 55 → Fin 55 → ℝ := fun i j => if j = i then 1 else 0
  have hδb : ∀ i : Fin 55, (if i.val == k.val then bOne else bZero).Mem (δ i k) := by
    intro i; by_cases h : k = i
    · subst h; simp [δ, bOne_mem]
    · have hne : (i.val == k.val) = false := by
        simp [beq_eq_false_iff_ne]; exact fun heq => h (Fin.ext heq.symm)
      simp [δ, h, hne, bZero_mem]
  let dQ : Fin 55 → ℝ[X] := fun j => C (δ 0 j) * X ^ 3
  let dR : Fin 55 → ℝ[X] := fun j => C (δ 1 j) * X ^ 3
  let dH : Fin 55 → ℝ[X] := fun j => rLin [δ 2 j, δ 3 j, δ 4 j, δ 5 j, δ 6 j] [X ^ 9, X ^ 8, X ^ 7, X ^ 6, X ^ 3]
  let dW : Fin 55 → List ℝ[X] := fun j => [dR j, dQ j, 0, 0]
  let dV : Fin 55 → List ℝ[X] := fun j => [dH j, dR j, dQ j, 0, 0]
  let dI : Fin 55 → ℝ[X] := fun j => dH j + drLin [z 7, z 8, z 9, z 10] [δ 7 j, δ 8 j, δ 9 j, δ 10 j] (hW z) (dW j)
  let dJ : Fin 55 → ℝ[X] := fun j => dR j + drLin [z 11, z 12, z 13] [δ 11 j, δ 12 j, δ 13 j] [hQ z, X ^ 2, X] [dQ j, 0, 0]
  let dT : Fin 55 → ℝ[X] := fun j => dI j * hJ z + hI z * dJ j
  let dA : Fin 55 → ℝ[X] := fun j => dT j + drLin [z 14, z 15, z 16, z 17, z 18] [δ 14 j, δ 15 j, δ 16 j, δ 17 j, δ 18 j] (hV z) (dV j)
  let dF : Fin 55 → ℝ[X] := fun j => drLin [z 19, z 20, z 21, z 22, z 23] [δ 19 j, δ 20 j, δ 21 j, δ 22 j, δ 23 j] (hV z) (dV j)
  let dG : Fin 55 → ℝ[X] := fun j => drLin [z 24, z 25, z 26, z 27, z 28] [δ 24 j, δ 25 j, δ 26 j, δ 27 j, δ 28 j] (hV z) (dV j)
  let dL : Fin 55 → ℝ[X] := fun j => dH j + drLin [z 29, z 30, z 31, z 32] [δ 29 j, δ 30 j, δ 31 j, δ 32 j] (hW z) (dW j)
  let dB : Fin 55 → ℝ[X] := fun j => (dA j * hA z + hA z * dA j) - (dF j * hF z + hF z * dF j) +
    (dL j * hL z + hL z * dL j) - (dG j * hG z + hG z * dG j)
  let dD : Fin 55 → ℝ[X] := fun j => (dA j * hL z + hA z * dL j) - (dF j * hG z + hF z * dG j)
  let dW2 : Fin 55 → List ℝ[X] := fun j => [dT j, dH j, dR j, dQ j, 0, 0]
  let dW3 : Fin 55 → List ℝ[X] := fun j => [dD j, dT j, dH j, dR j, dQ j, 0, 0]
  let dP : Fin 55 → ℝ[X] := fun j => dB j + drLin [z 33, z 34, z 35, z 36, z 37, z 38, z 39]
    [δ 33 j, δ 34 j, δ 35 j, δ 36 j, δ 37 j, δ 38 j, δ 39 j] (hW3 z) (dW3 j)
  let dQlast : Fin 55 → ℝ[X] := fun j => dD j + drLin [z 40, z 41, z 42, z 43, z 44, z 45]
    [δ 40 j, δ 41 j, δ 42 j, δ 43 j, δ 44 j, δ 45 j] (hW2 z) (dW2 j)
  let dRead : Fin 55 → List ℝ[X] := fun j => [dB j, dD j, dT j, dH j, dR j, dQ j, 0, 0, 0]
  let dout : Fin 55 → ℝ[X] := fun j => (dP j * hQlast z + hP z * dQlast j) +
    drLin [z 46, z 47, z 48, z 49, z 50, z 51, z 52, z 53, z 54]
      [δ 46 j, δ 47 j, δ 48 j, δ 49 j, δ 50 j, δ 51 j, δ 52 j, δ 53 j, δ 54 j] (hRead z) (dRead j)
  -- Step A: PolyDiffAt proof
  have hd_pow : ∀ m : ℕ, PolyDiffAt 55 (fun _ : VecN 55 => (X : ℝ[X]) ^ m) z (fun _ => 0) :=
    fun m => polyDiffAt_const _ _
  have hd_smul_pow : ∀ (i : Fin 55) (m : ℕ),
      PolyDiffAt 55 (fun w : VecN 55 => C (w i) * (X : ℝ[X]) ^ m) z (fun j => C (δ i j) * X ^ m) := by
    intro i m
    have h := polyDiffAt_C_mul (polyDiffAt_coord_C i z) (hd_pow m)
    convert h using 1
    ext j; simp [δ]
  have hdQ_p : PolyDiffAt 55 hQ z dQ := by
    have h := polyDiffAt_add (hd_pow 4) (hd_smul_pow 0 3)
    have hd : (fun j => (0 : ℝ[X]) + C (δ 0 j) * X ^ 3) = dQ := by ext j; simp [dQ]
    rw [hd] at h; exact h
  have hdR_p : PolyDiffAt 55 hR z dR := by
    have h := polyDiffAt_add (hd_pow 5) (hd_smul_pow 1 3)
    have hd : (fun j => (0 : ℝ[X]) + C (δ 1 j) * X ^ 3) = dR := by ext j; simp [dR]
    rw [hd] at h; exact h
  have hdH_p : PolyDiffAt 55 hH z dH := by
    have h1 := polyDiffAt_add (hd_pow 10) (hd_smul_pow 2 9)
    have h2 := polyDiffAt_add h1 (hd_smul_pow 3 8)
    have h3 := polyDiffAt_add h2 (hd_smul_pow 4 7)
    have h4 := polyDiffAt_add h3 (hd_smul_pow 5 6)
    have h5 := polyDiffAt_add h4 (hd_smul_pow 6 3)
    have hd : (fun j => (0 : ℝ[X]) + C (δ 2 j) * X ^ 9 + C (δ 3 j) * X ^ 8 +
        C (δ 4 j) * X ^ 7 + C (δ 5 j) * X ^ 6 + C (δ 6 j) * X ^ 3) = dH := by
      funext j; simp [dH, rLin, rLinAux]
    rw [hd] at h5; exact h5
  have hdW_p : List.Forall₂ (fun f df => PolyDiffAt 55 f z df)
      [hR, hQ, fun _ => X ^ 2, fun _ => X] [dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdR_p (List.Forall₂.cons hdQ_p (List.Forall₂.cons (hd_pow 2) (List.Forall₂.cons (by simpa using hd_pow 1) List.Forall₂.nil)))
  have hdV_p : List.Forall₂ (fun f df => PolyDiffAt 55 f z df)
      [hH, hR, hQ, fun _ => X ^ 2, fun _ => X] [dH, dR, dQ, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdH_p hdW_p
  have hdC : ∀ i : Fin 55, PolyDiffAt 55 (fun w : VecN 55 => C (w i)) z (fun j => C (δ i j)) := by
    intro i; convert polyDiffAt_coord_C i z using 1
  have hdI_p : PolyDiffAt 55 hI z dI :=
    polyDiffAt_add hdH_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 7) (List.Forall₂.cons (hdC 8) (List.Forall₂.cons (hdC 9) (List.Forall₂.cons (hdC 10) List.Forall₂.nil)))) hdW_p)
  have hdJ_p : PolyDiffAt 55 hJ z dJ :=
    polyDiffAt_add hdR_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 11) (List.Forall₂.cons (hdC 12) (List.Forall₂.cons (hdC 13) List.Forall₂.nil)))
      (List.Forall₂.cons hdQ_p (List.Forall₂.cons (hd_pow 2) (List.Forall₂.cons (by simpa using hd_pow 1) List.Forall₂.nil))))
  have hdT_p : PolyDiffAt 55 hT z dT := polyDiffAt_mul hdI_p hdJ_p
  have hdA_p : PolyDiffAt 55 hA z dA :=
    polyDiffAt_add hdT_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 14) (List.Forall₂.cons (hdC 15) (List.Forall₂.cons (hdC 16) (List.Forall₂.cons (hdC 17) (List.Forall₂.cons (hdC 18) List.Forall₂.nil))))) hdV_p)
  have hdF_p : PolyDiffAt 55 hF z dF :=
    polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 19) (List.Forall₂.cons (hdC 20) (List.Forall₂.cons (hdC 21) (List.Forall₂.cons (hdC 22) (List.Forall₂.cons (hdC 23) List.Forall₂.nil))))) hdV_p
  have hdG_p : PolyDiffAt 55 hG z dG :=
    polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 24) (List.Forall₂.cons (hdC 25) (List.Forall₂.cons (hdC 26) (List.Forall₂.cons (hdC 27) (List.Forall₂.cons (hdC 28) List.Forall₂.nil))))) hdV_p
  have hdL_p : PolyDiffAt 55 hL z dL :=
    polyDiffAt_add hdH_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 29) (List.Forall₂.cons (hdC 30) (List.Forall₂.cons (hdC 31) (List.Forall₂.cons (hdC 32) List.Forall₂.nil)))) hdW_p)
  have hdB_p : PolyDiffAt 55 hB z dB :=
    polyDiffAt_sub (polyDiffAt_add (polyDiffAt_sub (polyDiffAt_mul hdA_p hdA_p)
      (polyDiffAt_mul hdF_p hdF_p)) (polyDiffAt_mul hdL_p hdL_p)) (polyDiffAt_mul hdG_p hdG_p)
  have hdD_p : PolyDiffAt 55 hD z dD :=
    polyDiffAt_sub (polyDiffAt_mul hdA_p hdL_p) (polyDiffAt_mul hdF_p hdG_p)
  have hdW2_p : List.Forall₂ (fun f df => PolyDiffAt 55 f z df) [hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X] [dT, dH, dR, dQ, fun _ => 0, fun _ => 0] := List.Forall₂.cons hdT_p hdV_p
  have hdW3_p : List.Forall₂ (fun f df => PolyDiffAt 55 f z df) [hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X] [dD, dT, dH, dR, dQ, fun _ => 0, fun _ => 0] := List.Forall₂.cons hdD_p hdW2_p
  have hdP_p : PolyDiffAt 55 hP z dP :=
    polyDiffAt_add hdB_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 33) (List.Forall₂.cons (hdC 34) (List.Forall₂.cons (hdC 35) (List.Forall₂.cons (hdC 36) (List.Forall₂.cons (hdC 37) (List.Forall₂.cons (hdC 38) (List.Forall₂.cons (hdC 39) List.Forall₂.nil))))))) hdW3_p)
  have hdQlast_p : PolyDiffAt 55 hQlast z dQlast :=
    polyDiffAt_add hdD_p (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 40) (List.Forall₂.cons (hdC 41) (List.Forall₂.cons (hdC 42) (List.Forall₂.cons (hdC 43) (List.Forall₂.cons (hdC 44) (List.Forall₂.cons (hdC 45) List.Forall₂.nil)))))) hdW2_p)
  have hdRead_p : List.Forall₂ (fun f df => PolyDiffAt 55 f z df)
      [hB, hD, hT, hH, hR, hQ, fun _ => X ^ 2, fun _ => X, fun _ => 1]
      [dB, dD, dT, dH, dR, dQ, fun _ => 0, fun _ => 0, fun _ => 0] :=
    List.Forall₂.cons hdB_p (List.Forall₂.cons hdD_p (List.Forall₂.cons hdT_p (List.Forall₂.cons hdH_p (List.Forall₂.cons hdR_p (List.Forall₂.cons hdQ_p (List.Forall₂.cons (hd_pow 2) (List.Forall₂.cons (by simpa using hd_pow 1) (List.Forall₂.cons (by simpa using hd_pow 0) List.Forall₂.nil))))))))
  have hdout_p : PolyDiffAt 55 eight55HPoly z dout :=
    polyDiffAt_add (polyDiffAt_mul hdP_p hdQlast_p) (polyDiffAt_rLin _ _ _ _
      (List.Forall₂.cons (hdC 46) (List.Forall₂.cons (hdC 47) (List.Forall₂.cons (hdC 48) (List.Forall₂.cons (hdC 49) (List.Forall₂.cons (hdC 50) (List.Forall₂.cons (hdC 51) (List.Forall₂.cons (hdC 52) (List.Forall₂.cons (hdC 53) (List.Forall₂.cons (hdC 54) List.Forall₂.nil))))))))) hdRead_p)
  have hderiv_eq : fderiv ℝ eight55HMap z (Pi.single k 1) p = (dout k).coeff p.val := by
    have h := fderiv_single_of_polyDiffAt hdout_p (fun i : Fin 55 => i.val) (fun _ => 0) k p
    have hfn : (fun w (i : Fin 55) => (eight55HPoly w).coeff i.val - 0) = eight55HMap := by
      funext w i; simp [eight55HMap]
    rwa [hfn] at h
  rw [hderiv_eq]
  -- Step B: PolyMem proof for evalHJacCol
  dsimp only [evalHJacCol]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt]; simp only [Option.map_some, Option.getD_some]
  have hZm : PolyMem (0 : ℝ[X]) [] := polyMem_zero
  have hdQm : PolyMem (dQ k) _ := polyMem_scale (hδb 0) (polyMem_power 3)
  have hdRm : PolyMem (dR k) _ := polyMem_scale (hδb 1) (polyMem_power 3)
  have hdHm : PolyMem (dH k) _ := polyMem_bLin
    (List.Forall₂.cons (hδb 2) (List.Forall₂.cons (hδb 3) (List.Forall₂.cons (hδb 4) (List.Forall₂.cons (hδb 5) (List.Forall₂.cons (hδb 6) List.Forall₂.nil)))))
    (List.Forall₂.cons (polyMem_power 9) (List.Forall₂.cons (polyMem_power 8) (List.Forall₂.cons (polyMem_power 7) (List.Forall₂.cons (polyMem_power 6) (List.Forall₂.cons (polyMem_power 3) List.Forall₂.nil)))))
  have hWm := List.Forall₂.cons hp1.R0 (List.Forall₂.cons hp1.Q0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) List.Forall₂.nil)))
  have hdWm := List.Forall₂.cons hdRm (List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil)))
  have hVm := List.Forall₂.cons hp1.H0 hWm
  have hdVm := List.Forall₂.cons hdHm hdWm
  have hdIm : PolyMem (dI k) _ := polyMem_add hdHm (polyMem_dbLin
    (List.Forall₂.cons (hzs 7) (List.Forall₂.cons (hzs 8) (List.Forall₂.cons (hzs 9) (List.Forall₂.cons (hzs 10) List.Forall₂.nil))))
    (List.Forall₂.cons (hδb 7) (List.Forall₂.cons (hδb 8) (List.Forall₂.cons (hδb 9) (List.Forall₂.cons (hδb 10) List.Forall₂.nil)))) hWm hdWm)
  have hdJm : PolyMem (dJ k) _ := polyMem_add hdRm (polyMem_dbLin
    (List.Forall₂.cons (hzs 11) (List.Forall₂.cons (hzs 12) (List.Forall₂.cons (hzs 13) List.Forall₂.nil)))
    (List.Forall₂.cons (hδb 11) (List.Forall₂.cons (hδb 12) (List.Forall₂.cons (hδb 13) List.Forall₂.nil)))
    (List.Forall₂.cons hp1.Q0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) List.Forall₂.nil)))
    (List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil))))
  have hdTm : PolyMem (dT k) _ := polyMem_add (polyMem_mul hdIm hp1.J0) (polyMem_mul hp1.I0 hdJm)
  have hdAm : PolyMem (dA k) _ := polyMem_add hdTm (polyMem_dbLin
    (List.Forall₂.cons (hzs 14) (List.Forall₂.cons (hzs 15) (List.Forall₂.cons (hzs 16) (List.Forall₂.cons (hzs 17) (List.Forall₂.cons (hzs 18) List.Forall₂.nil)))))
    (List.Forall₂.cons (hδb 14) (List.Forall₂.cons (hδb 15) (List.Forall₂.cons (hδb 16) (List.Forall₂.cons (hδb 17) (List.Forall₂.cons (hδb 18) List.Forall₂.nil))))) hVm hdVm)
  have hdFm : PolyMem (dF k) _ := polyMem_dbLin
    (List.Forall₂.cons (hzs 19) (List.Forall₂.cons (hzs 20) (List.Forall₂.cons (hzs 21) (List.Forall₂.cons (hzs 22) (List.Forall₂.cons (hzs 23) List.Forall₂.nil)))))
    (List.Forall₂.cons (hδb 19) (List.Forall₂.cons (hδb 20) (List.Forall₂.cons (hδb 21) (List.Forall₂.cons (hδb 22) (List.Forall₂.cons (hδb 23) List.Forall₂.nil))))) hVm hdVm
  have hdGm : PolyMem (dG k) _ := polyMem_dbLin
    (List.Forall₂.cons (hzs 24) (List.Forall₂.cons (hzs 25) (List.Forall₂.cons (hzs 26) (List.Forall₂.cons (hzs 27) (List.Forall₂.cons (hzs 28) List.Forall₂.nil)))))
    (List.Forall₂.cons (hδb 24) (List.Forall₂.cons (hδb 25) (List.Forall₂.cons (hδb 26) (List.Forall₂.cons (hδb 27) (List.Forall₂.cons (hδb 28) List.Forall₂.nil))))) hVm hdVm
  have hdLm : PolyMem (dL k) _ := polyMem_add hdHm (polyMem_dbLin
    (List.Forall₂.cons (hzs 29) (List.Forall₂.cons (hzs 30) (List.Forall₂.cons (hzs 31) (List.Forall₂.cons (hzs 32) List.Forall₂.nil))))
    (List.Forall₂.cons (hδb 29) (List.Forall₂.cons (hδb 30) (List.Forall₂.cons (hδb 31) (List.Forall₂.cons (hδb 32) List.Forall₂.nil)))) hWm hdWm)
  have hdBm : PolyMem (dB k) _ :=
    polyMem_sub (polyMem_add (polyMem_sub (polyMem_add (polyMem_mul hdAm hp1.A0) (polyMem_mul hp1.A0 hdAm))
      (polyMem_add (polyMem_mul hdFm hp1.F0) (polyMem_mul hp1.F0 hdFm)))
      (polyMem_add (polyMem_mul hdLm hp1.L0) (polyMem_mul hp1.L0 hdLm)))
      (polyMem_add (polyMem_mul hdGm hp1.G0) (polyMem_mul hp1.G0 hdGm))
  have hdDm : PolyMem (dD k) _ :=
    polyMem_sub (polyMem_add (polyMem_mul hdAm hp1.L0) (polyMem_mul hp1.A0 hdLm))
      (polyMem_add (polyMem_mul hdFm hp1.G0) (polyMem_mul hp1.F0 hdGm))
  have hW2m := List.Forall₂.cons hp1.T0 hVm
  have hdW2m := List.Forall₂.cons hdTm hdVm
  have hW3m := List.Forall₂.cons hp2.D0 hW2m
  have hdW3m := List.Forall₂.cons hdDm hdW2m
  have hdPm : PolyMem (dP k) _ := polyMem_add hdBm (polyMem_dbLin
    (List.Forall₂.cons (hzs 33) (List.Forall₂.cons (hzs 34) (List.Forall₂.cons (hzs 35) (List.Forall₂.cons (hzs 36) (List.Forall₂.cons (hzs 37) (List.Forall₂.cons (hzs 38) (List.Forall₂.cons (hzs 39) List.Forall₂.nil)))))))
    (List.Forall₂.cons (hδb 33) (List.Forall₂.cons (hδb 34) (List.Forall₂.cons (hδb 35) (List.Forall₂.cons (hδb 36) (List.Forall₂.cons (hδb 37) (List.Forall₂.cons (hδb 38) (List.Forall₂.cons (hδb 39) List.Forall₂.nil))))))) hW3m hdW3m)
  have hdQlastm : PolyMem (dQlast k) _ := polyMem_add hdDm (polyMem_dbLin
    (List.Forall₂.cons (hzs 40) (List.Forall₂.cons (hzs 41) (List.Forall₂.cons (hzs 42) (List.Forall₂.cons (hzs 43) (List.Forall₂.cons (hzs 44) (List.Forall₂.cons (hzs 45) List.Forall₂.nil))))))
    (List.Forall₂.cons (hδb 40) (List.Forall₂.cons (hδb 41) (List.Forall₂.cons (hδb 42) (List.Forall₂.cons (hδb 43) (List.Forall₂.cons (hδb 44) (List.Forall₂.cons (hδb 45) List.Forall₂.nil)))))) hW2m hdW2m)
  have hReadm := List.Forall₂.cons hp2.B0 (List.Forall₂.cons hp2.D0 (List.Forall₂.cons hp1.T0 (List.Forall₂.cons hp1.H0 (List.Forall₂.cons hp1.R0 (List.Forall₂.cons hp1.Q0 (List.Forall₂.cons (polyMem_power 2) (List.Forall₂.cons (by simpa using polyMem_power 1) (List.Forall₂.cons (by simpa using polyMem_power 0) List.Forall₂.nil))))))))
  have hdReadm := List.Forall₂.cons hdBm (List.Forall₂.cons hdDm (List.Forall₂.cons hdTm (List.Forall₂.cons hdHm (List.Forall₂.cons hdRm (List.Forall₂.cons hdQm (List.Forall₂.cons hZm (List.Forall₂.cons hZm (List.Forall₂.cons hZm List.Forall₂.nil))))))))
  have hdoutm : PolyMem (dout k) _ :=
    polyMem_add (polyMem_add (polyMem_mul hdPm hp2.Qlast) (polyMem_mul hp2.P0 hdQlastm))
      (polyMem_dbLin
        (List.Forall₂.cons (hzs 46) (List.Forall₂.cons (hzs 47) (List.Forall₂.cons (hzs 48) (List.Forall₂.cons (hzs 49) (List.Forall₂.cons (hzs 50) (List.Forall₂.cons (hzs 51) (List.Forall₂.cons (hzs 52) (List.Forall₂.cons (hzs 53) (List.Forall₂.cons (hzs 54) List.Forall₂.nil)))))))))
        (List.Forall₂.cons (hδb 46) (List.Forall₂.cons (hδb 47) (List.Forall₂.cons (hδb 48) (List.Forall₂.cons (hδb 49) (List.Forall₂.cons (hδb 50) (List.Forall₂.cons (hδb 51) (List.Forall₂.cons (hδb 52) (List.Forall₂.cons (hδb 53) (List.Forall₂.cons (hδb 54) List.Forall₂.nil))))))))) hReadm hdReadm)
  exact hdoutm p.val

end Ch6Upper.Eight55H
