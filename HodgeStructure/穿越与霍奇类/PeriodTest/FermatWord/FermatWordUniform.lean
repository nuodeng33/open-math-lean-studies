import FermatWordFinite

namespace FermatWord
noncomputable section

variable {I : Type} [Fintype I]

def Clears (x : I → ℝ) (m : ℕ) : Prop := ∀ i, ∃ n : ℤ, (m : ℝ) * x i = n

omit [Fintype I] in
theorem point_clear {d : ℕ} [NeZero d] (a : I → ZMod d) :
    Clears (point a) d := by
  intro i
  refine ⟨(a i).val, ?_⟩
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [point,place,mul_div_cancel₀ _ hd]
  simp

omit [Fintype I] in
theorem clear_dvd {x : I → ℝ} {m n : ℕ} (hx : Clears x m)
    (hm : m ∣ n) : Clears x n := by
  obtain ⟨k,rfl⟩ := hm
  intro i
  obtain ⟨u,hu⟩ := hx i
  refine ⟨(k:ℤ)*u, ?_⟩
  rw [Nat.cast_mul,mul_comm _ (k:ℝ),mul_assoc,hu,Int.cast_mul,Int.cast_natCast]

omit [Fintype I] in
theorem clear_family (S : Set (I → ℝ)) (hs : S.Finite)
    (hc : ∀ x ∈ S, ∃ d : ℕ, 0 < d ∧ Clears x d) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ S, Clears x D := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨d,hd,hx⟩ := hc x (Set.mem_insert _ _)
    obtain ⟨n,hn,hc'⟩ := ih (fun y hy => hc y (Set.mem_insert_of_mem _ hy))
    refine ⟨d*n, Nat.mul_pos hd hn, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|h
    · exact clear_dvd hx (dvd_mul_right _ _)
    · exact clear_dvd (hc' _ h) (dvd_mul_left _ _)

omit [Fintype I] in
theorem clear_word {d : ℕ} [NeZero d] (a : I → ZMod d) (D : ℕ)
    (h : Clears (point a) D) (i : I) : d ∣ D * (a i).val := by
  obtain ⟨u,hu⟩ := h i
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [point,place, ← mul_div_assoc,div_eq_iff hd] at hu
  apply Int.natCast_dvd_natCast.mp
  refine ⟨u,?_⟩
  rw [mul_comm (d:ℤ)]
  exact_mod_cast hu

/-- One denominator for every balanced word of a fixed number of slots and
    the given age that has no nonempty, integrally removable subword. -/
theorem uniform (I : Type) [Fintype I] (b : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∀ {d : ℕ} [NeZero d] (a : I → ZMod d),
      (∀ i, a i ≠ 0) → Balanced a b → ¬ Removable a → ∀ i, d ∣ D * (a i).val := by
  classical
  let V (i j : I) : ℤ := if i = j then 1 else 0
  let c : I → ℚ := fun _ => 0
  have hc : ∀ x ∈ residue V c b, ∃ d, 0 < d ∧ Clears x d := by
    rintro x ⟨_,d,_,a,_,_,_,rfl⟩
    exact ⟨d,NeZero.pos d,point_clear a⟩
  obtain ⟨D,hD,full⟩ := clear_family _ (residue_finite V c b) hc
  refine ⟨D,hD,?_⟩
  intro d hd a ha hb hn
  have hx : point a = chart V c (point a) := by
    funext i
    simp [chart,origin,ray,c,dot,V]
  exact clear_word a D (full (point a) ⟨⟨_,hx⟩,d,hd,a,ha,hb,hn,rfl⟩)


def Raw {d : ℕ} (a : I → ZMod d) : Prop :=
  ∀ k : ℕ, Nat.Coprime k d → 2 * (∑ i, k * (a i).val % d) = Fintype.card I * d

theorem raw_balance {d : ℕ} [NeZero d] (a : I → ZMod d) (ha : Raw a) :
    Balanced a (Fintype.card I / (2:ℝ)) := by
  intro k hk _
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have eqn (i : I) :
      Int.fract (((k:ℝ) • point a) i) = ((k*(a i).val % d : ℕ) : ℝ) / d := by
    simp only [Pi.smul_apply, smul_eq_mul, point,place,← mul_div_assoc,
        ← Nat.cast_mul,Int.fract_div_natCast_eq_div_natCast_mod]
  simp_rw [eqn]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  have hh : (2:ℝ) * ((∑ i, k * (a i).val % d : ℕ):ℝ) = Fintype.card I * (d:ℝ) := by
    exact_mod_cast ha k hk
  field_simp
  linarith

theorem finite_denominator (I : Type) [Fintype I] :
    ∃ D : ℕ, 0 < D ∧ ∀ {d : ℕ} [NeZero d] (a : I → ZMod d),
      (∀ i, a i ≠ 0) → Raw a → ¬ Removable a → ∀ i, d ∣ D * (a i).val := by
  obtain ⟨D,hD,h⟩ := uniform I (Fintype.card I / (2:ℝ))
  exact ⟨D,hD,fun a ha hb => h a ha (raw_balance a hb)⟩

end
end FermatWord
