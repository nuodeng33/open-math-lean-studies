module
public import DeepProbe
@[expose] public section

/-! Only near-positive and negative escaping rows can move a late probe.
The barrier width uses their mass and not the size of any bounded row. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}

variable {mass : ℝ}

def Q (L : ℕ) (q : Row) := P q (probe L)
def near (L : ℕ) (q : Row) := -(T 1 q)/4 ≤ w L q
instance (L : ℕ) (q : Row) : Decidable (near L q) := inferInstanceAs (Decidable (_ ≤ _))

def H (L : ℕ) (s : ℝ) (q : Row) :=
  if s = -1 ∨ near L q then A s q * T s q else 0
def Dn (s : ℝ) (q : Row) := if s = -1 then A s q * T s q else 0

structure Ready (L : ℕ) (s : ℝ) (q : Row) : Prop extends Hot L s q where
  deep : s = -1 → T s q / 8 ≤ w L q

theorem signs (hs : s^2 = 1) : s = 1 ∨ s = -1 := by
  exact sq_eq_one_iff.mp hs

theorem Ready.size (u : Ready L s q) : 0 ≤ Dn s q ∧ Dn s q ≤ H L s q := by
  have hp := mul_nonneg u.read.le u.pos.le
  unfold Dn H
  split_ifs <;> simp_all only [true_or] <;> first | contradiction | tauto

theorem Hot.anchored (u : Hot L 1 q) (v : Regime L ε η) (hn : near L q)
    {i : Datum L} (hg : good i) :
    coeff i * (max (w L q) 0 + T 1 q/16) ≤ gate q.2 (x i) := by
  have hi := u.compare v hg
  unfold near at hn
  have hh : max (w L q) 0 + T 1 q /16 ≤ w L q + 5/16*T 1 q := by
    rcases le_total (w L q) 0 with h|h
    · rw [max_eq_right h];linarith only [hn]
    · rw [max_eq_left h];linarith only [u.pos]
  rw [one_mul,one_mul] at hi
  exact (mul_le_mul_of_nonneg_left hh (coeff_pos v i).le).trans hi

theorem Ready.compare (u : Ready L s q) (v : Regime L ε η) {i : Datum L} (hg : good i) :
    coeff i * (Q L q + H L s q/16) ≤ P q (x i) := by
  have hc := coeff_pos v i
  rcases signs u.sign with rfl|rfl
  · have ha : 0 < q.1 := by simpa [A] using u.read
    by_cases hn : near L q
    · have h1 := (u.toHot.anchored v hn hg).trans (le_max_left _ 0)
      simp only [Q,P,H,hn,or_true,↓reduceIte,A,one_mul]
      unfold w at h1
      linarith only [mul_le_mul_of_nonneg_left h1 ha.le]
    · have hw : w L q ≤ 0 := by unfold near at hn;linarith only [hn,u.pos]
      rw [H,if_neg (not_or.mpr ⟨by norm_num,hn⟩)]
      change coeff i * (q.1 * max (w L q) 0 + 0/16) ≤ _
      rw [max_eq_right hw,mul_zero,zero_div,add_zero,mul_zero]
      exact mul_nonneg ha.le (le_max_right _ _)
  · have ha : q.1 < 0 := by simpa [A] using u.read
    have hw := u.deep rfl
    have hw' : 0 ≤ w L q := by linarith only [hw,u.pos]
    have ht := u.toHot.compare v hg
    have he : max (gate q.2 (x i)) 0 ≤ coeff i * (w L q - T (-1) q/16) := by
      refine max_le ?_ (mul_nonneg hc.le (by linarith only [hw,u.pos]))
      unfold w
      linarith only [ht,mul_pos hc u.pos]
    rw [H,if_pos (.inl rfl)]
    change coeff i * (q.1 * max (w L q) 0 + _ /16) ≤ _
    rw [max_eq_left hw']
    unfold P A
    linarith only [mul_le_mul_of_nonpos_left he ha.le]

theorem Hot.read_change (u : Hot L s q) (v : Regime L ε η)
    (ma : Motion L η s mass q r) :
    |A s r - A s q| ≤ 2*η*B L*A s q ∧ 0 < A s r ∧ A s r ≤ 2*A s q := by
  have hp := v.pos
  have hb := bpos L
  have ha := u.read
  have hm : 0 ≤ N q := n2 _
  have he : |A s r-A s q| ≤ 2*η*B L*A s q := by
    linarith only [ma.read,mul_le_of_le_one_right (show 0 ≤ η*B L*N q by positivity) ma.le,
      mul_le_mul_of_nonneg_left u.thin (show 0 ≤ η*B L by positivity)]
  have hs := mul_le_mul_of_nonneg_right v.tiny ha.le
  exact ⟨he,by linarith only [hs,ha,(abs_le.mp he).1],
    by linarith only [hs,ha,(abs_le.mp he).2]⟩

theorem Hot.far (u : Hot L 1 q) (v : Regime L ε η)
    (ma : Motion L η 1 mass q r) (hf : ¬near L q) :
    max (w L q) 0 = 0 ∧ max (w L r) 0 = 0 ∧ w L r ≤ -(T 1 q) / 8 := by
  unfold near at hf
  have hh := (abs_le.mp (u.slow v ma).1).2
  exact ⟨max_eq_right (by linarith only [u.pos,hf]),max_eq_right
    (by linarith only [u.pos,hf,hh]),by linarith only [u.pos,hf,hh]⟩

theorem Hot.wbound (u : Hot L s q) (v : Regime L ε η) :
    max (w L q) 0 ≤ 2*B L*A s q := by
  have ha := u.read
  have hb := bpos L
  apply max_le _ (by positivity)
  exact (le_abs_self _).trans ((gate_bound (probe_size v) _).trans
    (show B L * N q ≤ _ by linarith only [mul_le_mul_of_nonneg_left u.thin hb.le]))

theorem Hot.jump (u : Hot L s q) (v : Regime L ε η)
    (ma : Motion L η s mass q r) : Q L r - Q L q ≤ H L s q / 40 := by
  have hp := v.pos
  have hb := bpos L
  have ha := u.read
  unfold H
  split
  next =>
    have ⟨hd,ha',hl⟩ := u.read_change v ma
    have hw : |w L r - w L q| ≤ η*B L^2*A s q := by
      rw [show w L r - w L q = gate (r.2-q.2) (probe L) by
        simp only [w,gate,Prod.fst_sub,Prod.snd_sub];ring]
      exact (gate_bound (probe_size v) _).trans (by
        linarith only [mul_le_mul_of_nonneg_left ma.hidden hb.le,
          mul_le_of_le_one_right (show 0 ≤ η*B L^2*A s q by positivity) ma.le])
    have hw' : |max (w L r) 0 - max (w L q) 0| ≤ η*B L^2*A s q := by
      rcases le_total (w L r) 0 with h1|h1 <;> rcases le_total (w L q) 0 with h2|h2 <;>
        simp only [max_eq_left,max_eq_right,h1,h2] <;>
        apply abs_le.mpr <;> constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
    have hu : |r.1-q.1| ≤ 2*η*B L*A s q := by
      rwa [A,A,← mul_sub,abs_mul,sign_abs u.sign,one_mul] at hd
    have hz : |r.1| ≤ 2*A s q := by rw [read_abs u.sign ha'];exact hl
    have h1 := (le_abs_self _).trans
      ((abs_mul (r.1-q.1) (max (w L q) 0)).le.trans (mul_le_mul hu
        ((abs_of_nonneg (le_max_right (w L q) 0)).le.trans (u.wbound v))
        (abs_nonneg _) (by positivity)))
    have h2 := (le_abs_self _).trans ((abs_mul r.1 (max (w L r) 0-max (w L q) 0)).le.trans
      (mul_le_mul hz hw' (abs_nonneg _) (by positivity)))
    change r.1 * max (w L r) 0 - q.1 * max (w L q) 0 ≤ _
    linarith only [h1,h2,mul_le_mul_of_nonneg_left u.cap
      (show 0 ≤ η*B L^2*A s q by positivity),mul_le_mul_of_nonneg_right v.cube
      (mul_nonneg ha.le u.pos.le),mul_pos ha u.pos]
  next h =>
    obtain ⟨hs,hf⟩ := not_or.mp h
    obtain rfl := (signs u.sign).resolve_right hs
    have hh := u.far v ma hf
    change r.1 * max (w L r) 0 - q.1 * max (w L q) 0 ≤ _
    rw [hh.1,hh.2.1]
    norm_num

#print axioms Ready.compare
#print axioms Hot.jump

end MAIS.CoinLine.Mixed.Geometry
