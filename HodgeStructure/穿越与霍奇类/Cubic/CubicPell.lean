import CubicSharp

namespace CubicBlocks

theorem pellStep {l m : ℤ} (h : l*(l+1)=3*m^2) :
    (7*l+12*m+3)*(7*l+12*m+3+1) = 3*(4*l+7*m+2)^2 := by
  linear_combination h

theorem unbounded (n : ℕ) :
    ∃ l m : ℤ, (n : ℤ) ≤ l ∧ 0 ≤ m ∧ l*(l+1) = 3*m^2 := by
  induction n with
  | zero => exact ⟨0,0,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨l,m,x,y,h⟩ := ih
    exact ⟨7*l+12*m+3,4*l+7*m+2,by omega,by omega,pellStep h⟩

theorem pellMin {l m : ℤ} (hl : 0 ≤ l) (hm : 0 ≤ m) (h : l*(l+1)=3*m^2)
    {M : Block} {d : ℤ} (hmv : Valid M d) (hb : 2*l+1 ≤ gain M) :
    2+3*(l+m) ≤ d := by
  obtain ⟨l',t,hd,hg,_,ht,hq,_⟩ := optimal hmv
  have hle : l ≤ l' := by omega
  have hm1 : m ≤ t-l' := by
    by_contra! bad
    have hw : m^2 > (t-l')^2 := by
      nlinarith [mul_pos (show 0 < m-(t-l') by omega) (show 0 < m+(t-l') by omega)]
    nlinarith [mul_nonneg (show 0 ≤ l'-l by omega) (show 0 ≤ l'+l+1 by omega)]
  omega

/-- Unbounded gains realized at the quadratic bound. Any larger gain still
    costs at least as much. -/
theorem sharpFamily (n : ℕ) :
    ∃ (M : Block) (l m : ℤ), (n : ℤ) ≤ l ∧ 0 ≤ m ∧ gain M = 2*l+1 ∧
      Valid M (2+3*(l+m)) ∧ l*(l+1)=3*m^2 ∧
      ∀ N d, Valid N d → gain M ≤ gain N → 2+3*(l+m) ≤ d := by
  obtain ⟨l,m,h,h0,hq⟩ := unbounded n
  have hl : 0 ≤ l := by omega
  have h1 : gain (form (l+m) m m (-2*m) l) = 2*l+1 := by
    rw [measured, show side l = l from max_eq_left (by omega)]
  exact ⟨_,l,m,h,h0,h1,build (pell m l h0 hl hq),hq,
    fun N d hv hg => pellMin hl h0 hq hv (h1 ▸ hg)⟩

end CubicBlocks
