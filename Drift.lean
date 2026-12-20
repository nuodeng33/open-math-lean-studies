module
public import GridPhysical
@[expose] public section

/-! Physical one-step estimates used uniformly by both supplemental dynamics.
The live mass and force are sums over the actual mask of the entire old net. -/
open Real
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry
variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ}

def dot (u v : Hidden) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def point (x : Point) : Hidden := (1,x)
def delta (u : Hidden) := u.2.2-u.2.1
def ctrl (L : ℕ) (ε : ℝ) (S : Net m) (j : Fin m) :=
  ∑ i ∈ live L (S j).2, residual ε S i
def force (L : ℕ) (ε : ℝ) (S : Net m) (j : Fin m) : Hidden :=
  ∑ i ∈ live L (S j).2, (residual ε S i * label i) • point (x i)

theorem n2 (u : Hidden) : 0 ≤ norm₂ u := Real.sqrt_nonneg _

theorem cauchy (u v : Hidden) : dot u v ^ 2 ≤ norm₂ u ^ 2 * norm₂ v ^ 2 := by
  rw [norm2_sq,norm2_sq]
  unfold dot
  linarith only [sq_nonneg (u.1*v.2.1-u.2.1*v.1),sq_nonneg (u.1*v.2.2-u.2.2*v.1),
    sq_nonneg (u.2.1*v.2.2-u.2.2*v.2.1)]

theorem dot_le (u v : Hidden) : |dot u v| ≤ norm₂ u * norm₂ v := by
  apply le_of_sq_le_sq _ (mul_nonneg (n2 u) (n2 v))
  rw [sq_abs,mul_pow]
  exact cauchy u v

theorem nadd (u v : Hidden) :
    norm₂ (u+v) ^ 2 = norm₂ u ^ 2 + 2*dot u v + norm₂ v ^ 2 := by
  simp only [norm2_sq,dot,Prod.fst_add,Prod.snd_add]
  ring

theorem ntriangle (u v : Hidden) : norm₂ (u+v) ≤ norm₂ u + norm₂ v := by
  apply le_of_sq_le_sq _ (add_nonneg (n2 u) (n2 v))
  rw [nadd]
  linarith only [(le_abs_self (dot u v)).trans (dot_le u v)]

theorem nscale (t : ℝ) (u : Hidden) : norm₂ (t • u) = |t| * norm₂ u := by
  unfold norm₂
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]

theorem nsum {α : Type*} (K : Finset α) (V : α → Hidden) :
    norm₂ (∑ i ∈ K, V i) ≤ ∑ i ∈ K, norm₂ (V i) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [norm₂]
  | @insert i K hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ntriangle _ _).trans (add_le_add le_rfl ih)

theorem label_abs (i : Datum L) : |label i| = 1 := by
  unfold label
  split <;> norm_num

theorem point_length (i : Datum L) : norm₂ (point (x i)) ≤ B L := by
  apply le_of_sq_le_sq _ (by unfold B; positivity)
  rw [norm2_sq]
  simpa only [point,ip,sq,one_mul] using x_ip_upper i

theorem ctrl_nn (hv : Valid L ε η) (S : Net m) (j : Fin m) : 0 ≤ ctrl L ε S j :=
  Finset.sum_nonneg (fun i _ => (res_pos hv.eps hv.upper S i).le)

theorem ctrl_le (hv : Valid L ε η) (S : Net m) (j : Fin m) : ctrl L ε S j ≤ 1 :=
  res_mass hv.length hv.eps hv.upper S (S j).2

theorem force_le (hv : Valid L ε η) (S : Net m) (j : Fin m) :
    norm₂ (force L ε S j) ≤ B L * ctrl L ε S j := by
  unfold force ctrl
  rw [Finset.mul_sum]
  apply (nsum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hp := res_pos hv.eps hv.upper S i
  rw [nscale,abs_mul,label_abs,mul_one,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right (point_length i) hp.le

theorem force_bias (hv : Valid L ε η) (S : Net m) (j : Fin m) :
    |(force L ε S j).1| ≤ ctrl L ε S j := by
  unfold force ctrl
  rw [Prod.fst_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp [point,abs_mul,label_abs,abs_of_pos (res_pos hv.eps hv.upper S i)]

theorem force_delta (hv : Valid L ε η) (S : Net m) (j : Fin m) :
    ctrl L ε S j ≤ delta (force L ε S j) ∧
    delta (force L ε S j) ≤ L * ctrl L ε S j := by
  have hp (i : Datum L) : 1 ≤ label i * ((x i).2 - (x i).1) ∧
      label i * ((x i).2 - (x i).1) ≤ L := by
    obtain ⟨a,b,c',d,_⟩ := encoded i
    unfold label x
    split
    · have hz : (p i:ℝ) + 1 ≤ c i := by exact_mod_cast (show p i+1 ≤ c i by omega)
      dsimp
      constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr c',Nat.cast_nonneg (α:=ℝ) (p i)]
    · have hz : (c i:ℝ) + 1 ≤ p i := by exact_mod_cast (show c i+1 ≤ p i by omega)
      dsimp
      constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr a,Nat.cast_nonneg (α:=ℝ) (c i)]
  simp only [ctrl,delta,force,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,
    Prod.smul_fst,smul_eq_mul,point,←Finset.sum_sub_distrib,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · linarith only [mul_le_mul_of_nonneg_left (hp i).1 (res_pos hv.eps hv.upper S i).le]
  · linarith only [mul_le_mul_of_nonneg_left (hp i).2 (res_pos hv.eps hv.upper S i).le]

theorem read_step (ε η : ℝ) (S : Net m) (j : Fin m) (L : ℕ) :
    (update L ε η S j).1 = (S j).1 + η * dot (S j).2 (force L ε S j) := by
  simp only [update,g,gate,dot,force,point,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hidden_step (ε η : ℝ) (S : Net m) (j : Fin m) (L : ℕ) :
    (update L ε η S j).2 = (S j).2 + (η * (S j).1) • force L ε S j := by
  ext <;> simp only [update,force,point,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,Prod.fst_add,Prod.snd_add]

theorem tilt_sq (hs : s^2 = 1) (u : Hidden) : tilt s u ^ 2 ≤ 2 * norm₂ u ^ 2 := by
  rw [tilt,mul_pow,hs,norm2_sq]
  linarith only [sq_nonneg (u.2.1+u.2.2),sq_nonneg u.1]

theorem tilt_step (j : Fin m) (ε η s : ℝ) (L : ℕ) (S : Net m) :
    tilt s (update L ε η S j).2 - tilt s (S j).2 =
    η * (s * (S j).1) * delta (force L ε S j) := by
  rw [hidden_step]
  simp only [tilt,delta,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def imbalance (q : Row) : ℝ := norm₂ q.2^2 - q.1^2

theorem radial_step (ε η : ℝ) (S : Net m) (j : Fin m) (L : ℕ) :
    imbalance (update L ε η S j) - imbalance (S j) =
    η^2 * ((S j).1^2 * norm₂ (force L ε S j)^2 - dot (S j).2 (force L ε S j)^2) := by
  have he (u w : Hidden) (a : ℝ) : dot u (a • w) = a * dot u w := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  unfold imbalance
  rw [hidden_step,read_step,nadd,nscale,mul_pow,sq_abs,he]
  ring

#print axioms radial_step
#print axioms force_delta
#print axioms hidden_step
end MAIS.CoinLine.Mixed.Geometry
