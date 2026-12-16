import ParityOppositePairClose
/-! Pick the actual label-oriented phase once; masks may still change on
every return to it. Nothing enforces any periodic mask. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter SingleTail MeasureTheory
open scoped Topology Classical
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {j : ℕ}

structure Opp (η : ℝ) (Y : ℕ → State) (U : Hidden) (t : Site) : Prop where
  he : 0 < η
  he' : η ≤ ηA
  hy : motion η Y
  ha0 : ∀ n, a (Y n) ≠ 0
  ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0)
  hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)
  hAlt : Alternates Y
  hql : η/2 < limitQ η U-1
  hqu : limitQ η U < 2
  hb : balanced U
  ht : g U t=0
  huniq : ∀ i, i≠t → g U i≠0
  hH : commonTangent (live L U) t ≠ 0
  ho : label t * normal (live L U) t < 0
  hi : 0 < label t * normal (insert t (live L U)) t

def J (j n : ℕ) := j+2*n
def M (Y : ℕ → State) (j n : ℕ) := live L (u (Y (J j n)))
def P (Y : ℕ → State) (j n : ℕ) := amplitude Y (J j n)
def D (Y : ℕ → State) (j n : ℕ) := P Y j n - amplitude Y (J j n+1)
def W (η : ℝ) (Y : ℕ → State) (U : Hidden) (t : Site) (j n : ℕ) :=
  pairReserve η (2-limitQ η U) (label t) U t (Y (J j n))
def ell (η : ℝ) (Y : ℕ → State) (U : Hidden) (j n : ℕ) :=
  SingleTail.exponent η U (M Y j n)

structure Phase (Y : ℕ → State) (U : Hidden) (t : Site) (j : ℕ) : Prop where
  pos : ∀ n, 0 < signedRead t (Y (J j n))
  neg : ∀ n, signedRead t (Y (J j n+1)) < 0
  same : ∀ n, live L (u (Y (J j n+1))) = M Y j n
  masks : ∀ n, M Y j n = if 0 < g (u (Y (J j n))) t then insert t (live L U) else live L U

theorem J_next (j n : ℕ) : J j (n+1) = J j n+2 := by unfold J;omega

theorem J_tendsto (j : ℕ) : Tendsto (J j) atTop atTop :=
  tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by change n ≤ j+2*n;omega) tendsto_id

theorem Opp.phase (h : Opp η Y U t) : ∃ j, Phase Y U t j := by
  have hh := oriented_alternates h.ha0 h.hAlt t
  have hm := opposite_pair_mask h.he h.hy h.ha h.hu h.ht h.huniq h.ho h.hi
  have hg := eventual_mask_eq h.hu h.ht h.huniq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (hm.and hg))
  obtain ⟨k,hk,hk'⟩ : ∃ k, N ≤ k ∧ 0 < signedRead t (Y k) := by
    by_cases e : 0 < signedRead t (Y N)
    · exact ⟨_,le_rfl,e⟩
    · exact ⟨N+1,Nat.le_succ _,(hN N le_rfl).1.mpr e⟩
  have hn (n : ℕ) : N ≤ J k n := hk.trans (Nat.le_add_right _ _)
  have hp (n : ℕ) : 0 < signedRead t (Y (J k n)) := by
    induction n with
    | zero => simpa [J] using hk'
    | succ n ih =>
      rw [J_next]
      exact (hN _ ((hn n).trans (Nat.le_succ _))).1.mpr
        (fun e => ((hN _ (hn n)).1.mp e) ih)
  refine ⟨k,hp,fun n => ?_,fun n => (hN _ (hn n)).2.1 (hp n),fun n => (hN _ (hn n)).2.2⟩
  exact lt_of_le_of_ne (le_of_not_gt (fun hn' => ((hN _ (hn n)).1.mp hn') (hp n)))
    (signedRead_ne t (h.ha0 _))

theorem Phase.which (e : Phase Y U t j) (n : ℕ) :
    M Y j n = live L U ∨ M Y j n = insert t (live L U) := by
  rw [e.masks]; split <;> simp

theorem Opp.Ppos (h : Opp η Y U t) (j n : ℕ) : 0 < P Y j n :=
  abs_pos.mpr (h.ha0 _)

theorem Opp.Plim (h : Opp η Y U t) (j : ℕ) : Tendsto (P Y j) atTop (𝓝 0) := by
  simpa only [abs_zero] using (h.ha.abs.comp (J_tendsto j))

theorem Opp.tout (h : Opp η Y U t) : t ∉ live L U := by
  rw [mem_live,h.ht]; exact lt_irrefl _

theorem label_sq (t : Site) : label t ^ 2 = 1 := by rw [←sq_abs,abs_label,one_pow]

#print axioms Opp.phase
end MAIS.CoinLine.Parity.Sparse
