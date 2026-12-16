import ParityGuardSign

/-! Control the transverse force on a full physical tube. This only
    freezes strict signs and leaves all 68 tied signs variable. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Mixed Length827Trap Filter Real
open scoped Topology

abbrev Alphabet := Fin 69 → Bool

def alphabet (m : Alphabet) : Choice := fun c _ => if hi : c/12 < 69 then m ⟨c/12,hi⟩ else false

def actualChoice (w : W) : Alphabet := fun i => decide (0 < lin (cut i.val) w)

theorem realized (w : W) : selects (alphabet (actualChoice w)) w := by
  intro i hi he
  simp only [Length827Bridge.onTie,alphabet,Nat.mul_div_cancel_left _ (by decide : 0<12)]
  rw [dif_pos (show i < 69 by omega)]
  simp [actualChoice]

def push (m : Choice) (z : Row) := lateral (force m 1 z.1 z.2)

def chamber (z : Row) := (∀ i : Site, H i ≠ 0 → 0 < (H i:ℝ)*g z.2 i) ∧
  (∀ k : Alphabet, nearD (alphabet k) (push (alphabet k) z))

attribute [local irreducible] pattern live

@[fun_prop] theorem push_cont (m : Choice) : Continuous (push m) := by
  unfold push force forceTerm g gate
  fun_prop

theorem chamber_base {t : ℝ} (ht : 0 < t) :
    (0,ray t) ∈ interior {z | chamber z} := by
  rw [mem_interior_iff_mem_nhds]
  have hx : ∀ᶠ z : Row in 𝓝 (0,ray t), ∀ i : Site, H i ≠ 0 → 0 < (H i:ℝ)*g z.2 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : H i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have h : 0 < (H i:ℝ)*g (ray t) i := by
      rw [ray_height,mul_left_comm,←sq]
      exact mul_pos (div_pos ht (by norm_num)) (sq_pos_of_ne_zero (by exact_mod_cast hi))
    have c : Continuous (fun z : Row => (H i:ℝ)*g z.2 i) := by unfold g gate;fun_prop
    exact ((c.tendsto (0,ray t)).eventually (lt_mem_nhds h)).mono fun _ hz _ => hz
  refine hx.and (eventually_all.mpr fun k => ?_)
  let m := alphabet k
  have hv : IsOpen {x | nearD m x} :=
    (isOpen_lt (show Continuous (fun x : W => |x.1-(drift m).1|) by fun_prop)
      (continuous_const (y:=(1/10000:ℝ)))).inter
      (isOpen_lt (show Continuous (fun x : W => |x.2-(drift m).2|) by fun_prop)
        (continuous_const (y:=(1/10000:ℝ))))
  have hw : push m (0,ray t) ∈ {x | nearD m x} := by
    simp only [Set.mem_setOf_eq,nearD,push,lateral_force,sub_self,abs_zero]
    norm_num
  exact (push_cont m).continuousAt.eventually (hv.eventually_mem hw)

def segmentI : Set ℝ := Set.Icc (1:ℝ) 100

theorem segment_mem {s η : ℝ} (he : 0 < η) (hs : 0 < s) (ha : arc η (terminal η s)) :
    s ∈ segmentI := by
  rw [terminal_arc he hs,qRay] at ha
  unfold Kval at ha
  constructor
  · by_contra! h
    nlinarith only [ha.1,hs,h]
  · by_contra! h
    nlinarith only [ha.2,h]

theorem chamber_tube {η : ℝ} (he : 0 < η) :
    ∃ ε > (0:ℝ), ∀ s, 0 < s → arc η (terminal η s) →
      ∀ S : State, distSq (terminal η s) S < ε → chamber (unpack S) := by
  let G : ℝ → Row := fun s => (0,terminal η s)
  have hc : Continuous G := by unfold G terminal ray;fun_prop
  have hC : IsCompact (G '' segmentI) := isCompact_Icc.image hc
  have hs : G '' segmentI ⊆ interior {z | chamber z} := by
    rintro _ ⟨s,⟨h,_⟩,rfl⟩
    exact chamber_base (div_pos (zero_lt_one.trans_le h) (sqrt_pos_of_pos he))
  obtain ⟨δ,hd,hv⟩ := hC.exists_thickening_subset_open isOpen_interior hs
  refine ⟨δ^2,sq_pos_of_pos hd,fun s h ha S hS => ?_⟩
  have hd' : dist (unpack S) (G s) < δ := by
    change dist (a S,u S) ((0:ℝ),terminal η s) < δ
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,dist_eq_norm]
    have hh := size_ge (u S-terminal η s)
    rw [distSq] at hS
    apply max_lt
    · apply lt_of_pow_lt_pow_left₀ 2 hd.le
      rw [sq_abs]
      linarith only [hh,sq_nonneg ‖u S-terminal η s‖,hS]
    · apply lt_of_pow_lt_pow_left₀ 2 hd.le
      linarith only [hh,sq_nonneg (a S),hS]
  exact (show unpack S ∈ {z | chamber z} from interior_subset
    (hv (Metric.mem_thickening_iff.mpr ⟨_,⟨_,segment_mem he h ha,rfl⟩,hd'⟩)))

end MAIS.CoinLine.Parity.Original
