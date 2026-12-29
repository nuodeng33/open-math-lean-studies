import CutComparison

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

theorem halfEnough {r : ℚ} (hr : 1/2 ≤ r) (a b : Phase) : Within r a b := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (a-b)
  change (x:Phase) = a-b at hx
  let z : ℤ := ⌊x + 1/2⌋
  have hz : ((z:ℚ):Phase) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (1:ℚ)).mpr ⟨z,by rw [zsmul_eq_mul,mul_one]⟩
  refine ⟨x-z,by rw [AddCircle.coe_sub,hz,sub_zero,hx],?_⟩
  have h₁ : (z:ℚ) ≤ x + 1/2 := Int.floor_le _
  have h₂ : x + 1/2 < (z:ℚ) + 1 := Int.lt_floor_add_one _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem firstDifferent {a b : ℕ → Phase} (ha : Chain a) (hb : Chain b)
    (hd : ∃ n, a n ≠ b n) :
    ∃ n, (∀ m < n, a m = b m) ∧ a n - b n = half := by
  classical
  let n := Nat.find hd
  have hn : a n ≠ b n := Nat.find_spec hd
  have he : ∀ m < n, a m = b m := fun m hm => not_not.mp (Nat.find_min hd hm)
  refine ⟨n,he,?_⟩
  have h : (2:ℕ) • (a n - b n) = 0 := by
    rcases n with _|k
    · exact (minusChain ha hb).first
    · rw [smul_sub,ha.step,hb.step,he _ (Nat.lt_succ_self k),sub_self]
  exact (onlyHalf _ h).resolve_left (sub_ne_zero.mpr hn)

theorem rigidPath {a b : ℕ → Phase} (ha : Chain a) (hb : Chain b)
    {r : ℚ} (hr : r < 1/2) (h : ∀ n, Within r (a n) (b n)) :
    ∀ n, a n = b n := by
  by_contra! hd
  obtain ⟨n,_,hn⟩ := firstDifferent ha hb hd
  obtain ⟨x,hx,hxx⟩ := h n
  have hh : Within r 0 half := by
    refine ⟨-x,by rw [AddCircle.coe_neg,hx,hn,zero_sub],by rwa [abs_neg]⟩
  exact (not_lt_of_ge (tightHalf.mp hh)) hr

omit [Fintype ι] in
theorem binaryFit {w : ι → ℕ → Phase} (hx : ∀ i, Chain (x i))
    (hw : ∀ i, Chain (w i)) {r : ℚ} (hr : 0 ≤ r) :
    (∃ f : G →+ Phase, ∀ i n, Within r (f (x i n)) (w i n)) ↔
    (∃ f : G →+ Phase, ∀ i n, f (x i n) = w i n) ∨ 1/2 ≤ r := by
  constructor
  · rintro ⟨f,hf⟩
    rcases lt_or_ge r (1/2) with hn|hn
    · exact .inl ⟨f, fun i => rigidPath (signal (hx i) f) (hw i) hn (hf i)⟩
    · exact .inr hn
  · rintro (⟨f,hf⟩|hg)
    · exact ⟨f,fun i n => by rw [hf]; exact fitSame hr _⟩
    · exact ⟨0,fun i n => halfEnough hg _ _⟩

end Dyad
