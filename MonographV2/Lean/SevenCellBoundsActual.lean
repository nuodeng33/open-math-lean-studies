import SevenShift0Actual
import SevenShift1Actual
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- The exact displayed binomial majorant from the original seven-volume
conditional tests, at an arbitrary point of the cell. -/
def realShiftBound (j : ℕ) (b t κ : ℝ) : ℝ :=
  ((shift0Rows j).map (fun l => (Nat.choose l (j/2):ℝ)*b^(l-j/2))).sum +
  ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*b^(e j)*
  (if j%2=0 then 1 else t^2) +
  (if j%2=0 then 0 else (Nat.choose 19 (j/2):ℝ)*b^(e j-1)*t*κ)

private theorem map_sum_mono (L : List ℕ) (f g : ℕ→ℝ) (h : ∀ l∈L, f l≤g l) :
    (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h l (List.mem_cons_self ..)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

/-- Every interior point is covered by the exact same rounded intercept
and rounded slope used in `stepRow`; no assumption of independence. -/
theorem realShiftBound_upper (n m k j : ℕ) (b t κ : ℝ)
    (hb0 : 0≤b) (hb : b≤(m:ℝ)/qd)
    (ht0 : 0≤t) (ht : t≤(A:ℝ)*n/B)
    (hk0 : 0≤κ) (hk : κ≤((k:ℝ)+1)/2880) :
    realShiftBound j b t κ ≤ scaleNat U (shift0 n m j + (k+1)*shift1 n m j) := by
  have hsum : ((shift0Rows j).map (fun l => (Nat.choose l (j/2):ℝ)*b^(l-j/2))).sum ≤
      ((shift0Rows j).map (fun l => (Nat.choose l (j/2):ℝ)*((m:ℝ)/qd)^(l-j/2))).sum := by
    apply map_sum_mono
    intro l _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb _) (Nat.cast_nonneg _)
  have hbt : 0≤(m:ℝ)/qd := hb0.trans hb
  have htt : 0≤(A:ℝ)*n/B := ht0.trans ht
  have htail : ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*b^(e j)*
      (if j%2=0 then 1 else t^2) ≤
      ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*((m:ℝ)/qd)^(e j)*
      (if j%2=0 then 1 else ((A:ℝ)*n/B)^2) := by
    by_cases hj : j%2=0 <;> simp only [hj,ite_true,ite_false]
    · gcongr
    · gcongr
  have hs0 : ((shift0Rows j).map (fun l => (Nat.choose l (j/2):ℝ)*b^(l-j/2))).sum +
      ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*b^(e j)*(if j%2=0 then 1 else t^2)
      ≤ scaleNat U (shift0 n m j) := (add_le_add hsum htail).trans (shift0_upper n m j)
  have hs1 : (if j%2=0 then 0 else (Nat.choose 19 (j/2):ℝ)*b^(e j-1)*t*κ) ≤
      ((k:ℝ)+1)*scaleNat U (shift1 n m j) := by
    have hh := mul_le_mul_of_nonneg_left (shift1_upper n m j) (by positivity : 0≤(k:ℝ)+1)
    apply le_trans _ hh
    by_cases hj : j%2=0 <;> simp only [hj,ite_true,ite_false]
    · simp
    · calc
        _ ≤ (Nat.choose 19 (j/2):ℝ)*((m:ℝ)/qd)^(e j-1)*((A:ℝ)*n/B)*(((k:ℝ)+1)/2880) := by gcongr
        _ = _ := by ring
  have hscale : scaleNat U (shift0 n m j + (k+1)*shift1 n m j) =
      scaleNat U (shift0 n m j)+((k:ℝ)+1)*scaleNat U (shift1 n m j) := by
    unfold scaleNat
    push_cast
    ring
  rw [hscale]
  exact add_le_add hs0 hs1

/-- The radius at any interior point is at least the arithmetic rounded
radius computed from the lower k and upper t endpoints. -/
theorem realRadius_lower (n k j : ℕ) (t κ : ℝ) (hn : 0<n)
    (ht0 : 0<t) (ht : t≤(A:ℝ)*n/B) (hk : (k:ℝ)/2880≤κ) :
    scaleNat U (rad n k j) ≤ ((1123/100:ℝ)*κ)^e j/t^(e j-2*(j%2)) := by
  have hleft : 0≤(Cn:ℝ)*k/Cd := by positivity
  have heq : (Cn:ℝ)*k/Cd=(1123/100:ℝ)*((k:ℝ)/2880) := by norm_num [Cn,Cd];ring
  have hnum : (Cn:ℝ)*k/Cd≤(1123/100:ℝ)*κ := by rw [heq];gcongr
  have hp : 0≤((1123/100:ℝ)*κ)^e j := pow_nonneg (hleft.trans hnum) _
  apply (rad_lower n k j hn).trans
  apply (div_le_div_iff₀ (pow_pos (ht0.trans_le ht) _) (pow_pos ht0 _)).mpr
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hleft hnum _) (pow_nonneg ht0.le _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht _) hp)

#print axioms realShiftBound_upper
#print axioms realRadius_lower
end
end ChapterSixVolume
