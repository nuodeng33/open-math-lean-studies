import FermatWordChart

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def point {d : ℕ} (a : I → ZMod d) : I → ℝ := fun i => place (a i)

def Balanced {d : ℕ} (a : I → ZMod d) (b : ℝ) : Prop :=
  ∀ k : ℕ, Nat.Coprime k d → ConstantAge b ((k:ℝ) • point a)

def mult (D : ℕ) (u : (ZMod D)ˣ) : ℝ := u.val.val

def times (D : ℕ) [NeZero D] (x : I → ℝ) (u : (ZMod D)ˣ) : I → ℝ :=
  mult D u • x

theorem unit_mass (D q : ℕ) [NeZero D] [NeZero q] (hq : q ∣ D) (r : ℝ) :
    (q.totient : ℝ) *
     (∑ u : (ZMod D)ˣ, if ZMod.unitsMap hq u = 1 then r else 0) = D.totient * r := by
  have h := character_push (ZMod.unitsMap hq) (ZMod.unitsMap_surjective hq)
    (fun i => if i = 1 then r else 0)
  simpa only [ZMod.card_units_eq_totient, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

theorem unit_integer {D q : ℕ} [NeZero D] [NeZero q] (hq : q ∣ D)
    (u : (ZMod D)ˣ) (hu : ZMod.unitsMap hq u = 1)
    (a : ℚ) (ha : a.den ∣ q) :
    ∃ j : ℤ, mult D u * a = (a:ℝ) + j := by
  have hm : ((u.val.val : ℕ) : ZMod q) = 1 := by
    rw [← ZMod.cast_eq_val, ← ZMod.unitsMap_val hq u,hu,Units.val_one]
  have hev : u.val.val ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,hm,Nat.cast_one]
  have hd := (hev.of_dvd ha).dvd
  obtain ⟨k,hk⟩ := hd
  refine ⟨-(a.num * k), ?_⟩
  have h : (1:ℝ) - mult D u = (a.den:ℝ) * k := by
    unfold mult
    exact_mod_cast hk
  have ha' : (a:ℝ) * a.den = a.num := by exact_mod_cast a.mul_den_eq_num
  rw [show mult D u = 1 - a.den * (k:ℝ) from by linarith, Int.cast_neg,Int.cast_mul,← ha']
  ring

theorem unit_chart {D q : ℕ} [NeZero D] [NeZero q] (hq : q ∣ D)
    (u : (ZMod D)ˣ) (hu : ZMod.unitsMap hq u = 1)
    (V : I → J → ℤ) (c : I → ℚ) (hc : ∀ i, (c i).den ∣ q)
    (z t : J → ℝ) (b : I → ℝ) :
    peak b (times D (chart V c z) u + ray V t) =
    peak b (chart V c (mult D u • z) + ray V t) := by
  apply peak_congr
  intro i
  obtain ⟨j,hj⟩ := unit_integer hq u hu (c i) (hc i)
  simp only [times,chart,ray_scale,origin,Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, hj]
  rw [add_right_comm _ (j:ℝ),add_right_comm _ (j:ℝ),Int.fract_add_intCast]

theorem amplification (r ρ M : ℝ) (hr : 0 ≤ r) (hρ : r < ρ) :
    ∃ L : ℕ, M * r ^ L < ρ ^ L := by
  have hp := lt_of_le_of_lt hr hρ
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hp.le) ((div_lt_one hp).mpr hρ)).const_mul M
  rw [mul_zero] at lim
  obtain ⟨L,hL⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  change M * (r / ρ) ^ L < 1 at hL
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hp L)] at hL
  exact ⟨L,hL⟩

end
end FermatWord
