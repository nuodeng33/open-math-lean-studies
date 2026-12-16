import ParityFrozen
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real

def Snap (S X : State) (T : ℝ) :=
  ∀ v : Site, |(if 0 < g (u S) v then g (u X) v else 0)-max (g (u X) v) 0| ≤ T

theorem snap_approx {S V X : State} {T : ℝ}
    (h : live L (u V)=live L (u S))
    (ht : ∀ i : Site, |g (u X) i-g (u V) i| ≤ T) : Snap S X T := by
  let r := T/(2000000*margin)
  have hr : 2000000*(margin*r)=T := by
    rw [←mul_assoc]
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) margin_pos).ne'
  have hh := edge (T:=r) h (fun i => (ht i).trans_eq hr.symm)
  exact fun i => (hh i).trans_eq hr

theorem snap_work {S X V : State} {M T : ℝ} (hm : |a S| ≤ M)
    (ht : 0 ≤ T) (hX : Snap S X T) (hV : Snap S V T) :
    a S*(∑ i : Site, jet S (u X-u V) i) - work S V X ≤ 2*M*T := by
  have hsum : 2*M*T = ∑ v : Site, weight eps v*(2*M*T) := by
    rw [←sum_mul,total_weight (by decide : 0<L),one_mul]
  rw [hsum,work,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  let J := fun U : State => if 0 < g (u S) i then g (u U) i else 0
  let Z := fun U : State => max (g (u U) i) 0
  have hh : |(J X-Z X)-(J V-Z V)| ≤ 2*T :=
    (abs_sub _ _).trans (by linarith only [show |J X-Z X| ≤ T from hX i,show |J V-Z V| ≤ T from hV i])
  have hx : (if 0 < g (u S) i then g (u X-u V) i else 0) = J X-J V := by
    unfold J
    split
    · simp only [g,gate,Prod.fst_sub,Prod.snd_sub]
      ring
    · ring
  have hu := drive_bound (a S) (inputZ S i)
  have h1 : |drive (a S) (inputZ S i)*label i*((J X-Z X)-(J V-Z V))| ≤ 2*M*T := by
    rw [abs_mul,abs_mul,abs_label,mul_one]
    exact (mul_le_mul (hu.trans hm) hh (abs_nonneg _) ((abs_nonneg _).trans hm)).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1)
    (weight_pos input.2.2.1 input.2.2.2.1.le i).le)
  unfold jet flow
  rw [hx]
  change a S * (β S i * label i * (J X - J V)) - weight eps i*drive (a S) (inputZ S i) *
    (label i * Z X - label i * Z V) ≤ _
  rw [β_eq,drive]
  exact le_of_eq (by ring)

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ}

def paint (Y : ℕ → State) (i : ℕ) := live L (u (Y i))

theorem snap_both (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hm : 0 < M) (hr : Drift.Rich σ (meter Y) (paint Y) l r)
    (hi : l ≤ i) (hi' : i < r) :
    Snap (Y i) (Y r) (2000000*(η*M*(σ*(meter Y r-meter Y l)))) ∧
    Snap (Y i) (Y l) (2000000*(η*M*(σ*(meter Y r-meter Y l)))) := by
  obtain ⟨⟨b,hb,hb',hd,ht⟩,⟨c,hc,hc',hf,hu⟩⟩ := hr i hi hi'
  constructor
  · apply snap_approx (V:=Y c) hf
    intro v
    exact ((h.sub hc le_rfl).travel2 he hy hc'.le le_rfl le_rfl hc'.le v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num))
  · apply snap_approx (V:=Y b) hd
    intro v
    exact ((h.sub le_rfl hb'.le).travel2 he hy le_rfl hb hb le_rfl v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num))

def adjust (η : ℝ) (Y : ℕ → State) (l r : ℕ) := running (J η) Y r-running (J η) Y l
def projD (Y : ℕ → State) (l r i : ℕ) := dot (u (Y r)-u (Y l)) (u (Y i))

theorem projD_est (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hM : 0 < M) (hs : 0 < σ) (hr : Drift.Rich σ (meter Y) (paint Y) l r)
    (hu : 2000000*η*M^2*(meter Y r-meter Y l) ≤ σ)
    (hi : l ≤ i) (hi' : i < r) :
    projD Y l r (i+1) - projD Y l r i ≤
      η*adjust η Y l r+14000000*σ*η^2*M^2*(meter Y r-meter Y l) := by
  have ht := sub_nonneg.mpr (meter_mono Y (hi.trans hi'.le))
  obtain ⟨h1,h2⟩ := snap_both h he hy hM hr hi hi'
  have hh := snap_work (h.band i hi hi').2.2 (by positivity) h1 h2
  have hf := frozen h he hy hi hi' hM hs hu
  unfold projD adjust
  rw [hy,jet_step]
  linarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_left hf he.le]

end MAIS.CoinLine.Parity
