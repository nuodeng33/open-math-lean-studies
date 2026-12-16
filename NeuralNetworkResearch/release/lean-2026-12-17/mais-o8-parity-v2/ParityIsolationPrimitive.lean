import ParityIsolationOrientation
/-! # Rational primitive slope of every visible top endpoint with two ties. -/
noncomputable section
namespace MAIS.CoinLine.ParityIsolation
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

structure Primitive (U : Hidden) where
  sign : ℤ
  a : ℕ
  b : ℕ
  z : ℤ
  scale : ℝ
  sign_spec : sign = 1 ∨ sign = -1
  a_pos : 0 < a
  b_pos : 0 < b
  a_bound : a ≤ L
  b_bound : b ≤ L
  coprime : a.Coprime b
  lambda_pos : 0 < scale
  rep : U = (scale*z, scale*sign*b, -(scale*a))
  falling : sign = -1 → b < a

theorem primitive_relation {U : Hidden} {i j : Site} (hc : c i < c j)
    (hi : g U i = 0) (hj : g U j = 0) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hp : 0 < (σ:ℝ)*U.2.1) (hy : U.2.2 < 0)
    (hneg : σ = -1 → U.2.2 < U.2.1) : Nonempty (Primitive U) := by
  let A : ℤ := σ*((p j:ℤ)-p i)
  let B : ℕ := c j-c i
  let P : ℝ := σ*U.2.1
  let N : ℝ := -U.2.2
  have hP : 0 < P := hp
  have hN : 0 < N := neg_pos.mpr hy
  have hB : 0 < B := Nat.sub_pos_of_lt hc
  have hBj : B ≤ L := (Nat.sub_le _ _).trans (encoded j).2.2.1
  have hσ₂ : (σ:ℝ)*(σ:ℝ) = 1 := by rcases hσ with h|h <;> norm_num [h]
  have hcB : (B:ℝ) = (c j:ℝ)-c i := Nat.cast_sub hc.le
  change U.1+U.2.1*p i+U.2.2*c i = 0 at hi
  change U.1+U.2.1*p j+U.2.2*c j = 0 at hj
  have hAB : P*(A:ℝ) = N*B := by
    unfold P A N
    push_cast
    rw [hcB]
    linear_combination ((p j:ℝ)-p i)*U.2.1*hσ₂+hj-hi
  have hA0 : 0 < (A:ℝ) := pos_of_mul_pos_right (show 0 < P*(A:ℝ) by rw [hAB]; positivity) hP.le
  have hA : 0 < A := by exact_mod_cast hA0
  have hAL : A ≤ L := by
    have hpj := (encoded j).1
    have hpi := (encoded i).1
    rcases hσ with h|h <;> simp [A,h] <;> omega
  let a0 := A.toNat
  have hva : (a0:ℤ) = A := Int.toNat_of_nonneg hA.le
  have ha0 : 0 < a0 := by omega
  have haL : a0 ≤ L := by omega
  let d0 := a0.gcd B
  have hd0 : 0 < d0 := Nat.gcd_pos_of_pos_left _ ha0
  let a := a0/d0
  let b := B/d0
  have hdA : a*d0 = a0 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hdB : b*d0 = B := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have ha : 0 < a := Nat.pos_of_ne_zero fun hz => (Nat.ne_of_gt ha0) (by simpa only [hz,zero_mul] using hdA.symm)
  have hb : 0 < b := Nat.pos_of_ne_zero fun hz => (Nat.ne_of_gt hB) (by simpa only [hz,zero_mul] using hdB.symm)
  have hda : (a:ℝ)*d0 = (A:ℝ) := by
    have hh : (a0:ℝ) = (A:ℝ) := by exact_mod_cast hva
    rw [←hh]
    exact_mod_cast hdA
  have hdb : (b:ℝ)*d0 = (B:ℝ) := by exact_mod_cast hdB
  have hrel : P*a = N*b := by
    rw [←hda,←hdb] at hAB
    exact mul_right_cancel₀ (by positivity : (d0:ℝ) ≠ 0)
      (by linear_combination hAB)
  let k := P/(b:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hkb : k*b = P := div_mul_cancel₀ _ (by positivity)
  have hka : k*a = N := by
    apply mul_right_cancel₀ (by positivity : (b:ℝ) ≠ 0)
    linear_combination a*hkb+hrel
  have hv : U.2.1 = k*σ*b := by unfold P at hkb; linear_combination -(σ:ℝ)*hkb-U.2.1*hσ₂
  let z : ℤ := a*(c i : ℤ)-σ*b*p i
  refine ⟨⟨σ,a,b,z,k,hσ,ha,hb,(Nat.div_le_self ..).trans haL,(Nat.div_le_self ..).trans hBj,
    Nat.coprime_div_gcd_div_gcd hd0,hk,?_,?_⟩⟩
  · have hvc : U.2.2 = -(k*a) := by unfold N at hka; linarith only [hka]
    have hz : U.1 = k*z := by
      dsimp [z]
      push_cast
      rw [hv,hvc] at hi
      linear_combination hi
    exact Prod.ext hz (Prod.ext hv hvc)
  · intro he
    have w := hneg he
    have hc : U.2.2 = -(k*a) := by unfold N at hka; linarith only [hka]
    rw [hv,hc,he] at w
    push_cast at w
    exact_mod_cast (lt_of_mul_lt_mul_left (show k*(b:ℝ) < k*a by linarith only [w]) hk.le)

#print axioms primitive_relation

theorem primitive_of_visible_top {U : Hidden} (hb : balanced U) (hv : 0 < gate U (probe L))
    (htop : ∃ t : Site, c t = L ∧ 0 < g U t)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) : Nonempty (Primitive U) := by
  obtain ⟨t,ht,ha⟩ := htop
  obtain ⟨i,j,hij,hi,hj⟩ := htie
  have hnc := different_coin (nonzero_price hv ht ha hi) hij hi hj
  obtain ⟨i,j,hc,hi,hj⟩ : ∃ i j : Site, c i < c j ∧ g U i = 0 ∧ g U j = 0 := by
    rcases lt_or_gt_of_ne hnc with h|h
    · exact ⟨i,j,h,hi,hj⟩
    · exact ⟨j,i,h,hj,hi⟩
  rcases oriented hb hv ht ha hi with h|h
  · exact primitive_relation hc hi hj (σ:=1) (Or.inl rfl) (by simpa using h.1) h.2
      (by norm_num)
  · exact primitive_relation hc hi hj (σ:=-1) (Or.inr rfl)
      (by simpa using neg_pos.mpr h.1) (h.2.trans h.1) (fun _ => h.2)

theorem primitive_of_low_visible_end {η : ℝ} {S : State} {U : Hidden}
    (h : VisibleEnd η S U) (hE : energy (unpack S) ≤ 47/η)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    Nonempty (Primitive U) :=
  primitive_of_visible_top h.2.2.1 h.2.2.2.2.1 (h.2.2.2.2.2.2.2.2 hE) htie

#print axioms primitive_of_low_visible_end

end MAIS.CoinLine.ParityIsolation
