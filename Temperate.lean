module
public import StripNetwork
@[expose] public section

/-! Extract the partition of rows from their initial conditions.
The bounded part has vanishing active mass, not necessarily fixed gates. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}
variable {D : ℕ → Net m} {K : Finset (Fin m)} {σ : Fin m → ℝ} {C : ℝ}

variable {R : ℕ → Row} {M : ℕ → ℝ}

structure Quiet (L : ℕ) (R : ℕ → Row) (M : ℕ → ℝ) : Prop where
  bounds : ∃ c, ∀ n x, norm₂ (point x) ≤ B L → |P (R n) x| ≤ c
  vanish : Tendsto M atTop (𝓝 0)

theorem zero_mass (h : off L (S j).2) (ε : ℝ) : ctrl L ε S j = 0 :=
  Finset.sum_eq_zero fun i hi => False.elim ((h i).not_gt (mem_live.mp hi))

theorem still_quiet (_v : Regime L ε η) (h : ∀ n, D n j = D 0 j)
    (hz : off L (D 0 j).2) : Quiet L (rows D j) (masses L ε D j) := by
  constructor
  · refine ⟨|(D 0 j).1| *(B L * N (D 0 j)),fun n x hx => ?_⟩
    unfold P rows
    rw [h n,abs_mul,abs_of_nonneg (le_max_right (gate (D 0 j).2 x) 0)]
    exact mul_le_mul_of_nonneg_left
      (max_le ((le_abs_self _).trans (gate_bound hx _))
        (mul_nonneg (bpos L).le (n2 _))) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    exact (zero_mass (L:=L) (show off L (D n j).2 by rw [h n];exact hz) ε).symm

theorem Stays.integrates (h : Stays L η s R M) (v : Valid L ε η)
    (hd : ¬ escapes s R) : ∃ t, Tendsto (fun n => T s (R n)) atTop (𝓝 t) := by
  have hb : BddAbove (Set.range fun n => T s (R n)) :=
    by_contra fun hnb => hd (tendsto_atTop_atTop_of_monotone' (h.mono v) hnb)
  exact ⟨_,tendsto_atTop_ciSup (h.mono v) hb⟩

theorem Stays.shifts (h : Stays L η s R M) (v : Valid L ε η) (hd : ¬ escapes s R) :
    Tendsto (fun n => T s (R (n+1)) - T s (R n)) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := h.integrates v hd
  simpa using (ht.comp (tendsto_add_atTop_nat 1)).sub ht

theorem Stays.bounded (h : Stays L η s R M) (v : Valid L ε η) (hd : ¬ escapes s R) :
    ∃ C, ∀ n, N (R n) ≤ C ∧ A s (R n) ≤ C := by
  have hb : BddAbove (Set.range fun n => T s (R n)) :=
    by_contra fun hnb => hd (tendsto_atTop_atTop_of_monotone' (h.mono v) hnb)
  obtain ⟨b,hb⟩ := hb
  refine ⟨N (R 0) + B L * (b-T s (R 0)) + A s (R 0),fun n => ?_⟩
  have hi : T s (R n) ≤ b := hb ⟨n,rfl⟩
  have hh := mul_le_mul_of_nonneg_left hi (bpos L).le
  have ⟨hn,ha⟩ := h.span v n
  constructor <;> linarith only [hh,hn,ha,h.pos 0]

theorem Stays.quiet (h : Stays L η s R M) (v : Valid L ε η)
    (hd : ¬ escapes s R) (hp : ∃ c, 0 < c ∧ ∀ n, 0 < M n → c ≤ A s (R n)) :
    Quiet L R M := by
  constructor
  · obtain ⟨c,hc⟩ := h.bounded v hd
    refine ⟨c*(B L*c),fun n x hx => ?_⟩
    rw [P,abs_mul,abs_of_nonneg (le_max_right (gate (R n).2 x) 0),read_abs h.sign (h.pos n)]
    have hp := (h.pos n).le.trans (hc n).2
    exact mul_le_mul (hc n).2
      (max_le (((le_abs_self _).trans (gate_bound hx _)).trans
        (mul_le_mul_of_nonneg_left (hc n).1 (bpos L).le)) (mul_nonneg (bpos L).le hp))
      (le_max_right _ _) hp
  · obtain ⟨c,hc,hc'⟩ := hp
    have hh := mul_pos v.pos hc
    have ht : Tendsto (fun n => (T s (R (n+1))-T s (R n))/(η*c)) atTop (𝓝 0) := by
      simpa using (h.shifts v hd).div_const (η*c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (h.step n).nn) (fun n => (le_div_iff₀ hh).2 ?_)
    rcases (h.step n).nn.eq_or_lt with hz|hz
    · rw [←hz,zero_mul];exact sub_nonneg.mpr ((h.step n).incr v (h.pos n))
    · linarith only [(h.step n).lo,mul_le_mul_of_nonneg_left (hc' n hz)
        (mul_nonneg v.pos.le hz.le)]

def Fast (L : ℕ) (ε η s : ℝ) (D : ℕ → Net m) (j : Fin m) :=
  Stays L η s (rows D j) (masses L ε D j) ∧ escapes s (rows D j)

theorem Runs.stays (d : Runs L ε η D) (v : Valid L ε η) (hs : s^2 = 1)
    (hp : ∀ n, 0 < A s (D n j)) : Stays L η s (rows D j) (masses L ε D j) := by
  refine ⟨hs,hp,fun n => ?_⟩
  unfold rows
  rw [d n]
  exact motion v hs (hp n)

theorem Fast.ready (v : Regime L ε η) (d : Runs L ε η D)
    (h : Fast L ε η s D j) : ∀ᶠ n in atTop, Ready L s (D n j) := by
  have hh := hot h.1 v h.2
  by_cases he : s = -1
  · subst s
    filter_upwards [hh,deep_probe v d h.1 h.2] with n hn hg
    exact ⟨hn,fun _ => hg⟩
  filter_upwards [hh] with n hn
  exact ⟨hn,fun hx => (he hx).elim⟩

theorem pure_floor (h : ∃ s d, Pure L (S j) s d) (v : Valid L ε η) :
    ∃ s, s^2 = 1 ∧ (∀ n, 0 < A s (evolve L ε η S n j)) ∧
      ∃ c, 0 < c ∧ ∀ n, 0 < ctrl L ε (evolve L ε η S n) j → c ≤ A s (evolve L ε η S n j) := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨p,_,ht⟩ := hp.to_tracks
  refine ⟨-p.y,by rw [neg_sq,p.sign],fun n => (ht.all v n).1,p.δ,p.gap,fun n hn => ?_⟩
  by_cases he : off L (evolve L ε η S n j).2
  · exact ((zero_mass he ε).not_gt hn).elim
  unfold off at he
  push_neg at he
  obtain ⟨i,hi⟩ := he
  exact ((ht.all v n).active (mem_live.mpr hi)).2.le

theorem dynamical_row (v : Regime 4 ε η) (h : S j ∈ classified) :
    Quiet 4 (rows (evolve 4 ε η S) j) (masses 4 ε (evolve 4 ε η S) j) ∨
    ∃ s, Fast 4 ε η s (evolve 4 ε η S) j := by
  by_cases h0 : off 4 (S j).2
  · left
    exact still_quiet v (fun n => off_all h0 n) h0
  have hf : ∃ s, s^2 = 1 ∧ (∀ n, 0 < A s (evolve 4 ε η S n j)) ∧
      ∃ c, 0 < c ∧ ∀ n, 0 < ctrl 4 ε (evolve 4 ε η S n) j → c ≤ A s (evolve 4 ε η S n j) := by
    by_cases h1 : ∃ s d, Pure 4 (S j) s d
    · exact pure_floor h1 v.toValid
    have he : ∃ s b γ, Fence 4 s b γ (S j) := by
      rcases h with (h|h)|(h|⟨s,h⟩)
      · contradiction
      · exact dominant_entrance h
      · contradiction
      · exact ⟨_,_,_,cone_entrance h⟩
    obtain ⟨s,b,γ,hp⟩ := he
    exact ⟨s,hp.sign,fun n => (fence_forever v hp n).1.pos,(T s (S j)+b)/18,
      div_pos hp.tilt (by norm_num),fun n _ => by linarith only [(fence_forever v hp n).2]⟩
  obtain ⟨s,hs,hp,hc⟩ := hf
  have d : Runs 4 ε η (evolve 4 ε η S) := fun _ => rfl
  have hh := d.stays v.toValid hs hp
  by_cases he : escapes s (rows (evolve 4 ε η S) j)
  · exact .inr ⟨s,hh,he⟩
  · exact .inl (hh.quiet v.toValid he hc)

#print axioms dynamical_row

end MAIS.CoinLine.Mixed.Geometry
