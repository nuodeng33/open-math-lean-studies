module

public import RankCompetition.NR01.FluxChart
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FunProp

/-!
A decomposition into half-open rectangles is checked at its leaves by
integer arithmetic. Continuity handles both missing endpoints, including
the two degenerate fibers of the disk.
-/

@[expose] public section
set_option autoImplicit false
open Set
namespace RankCompetition.NR01.Flux.Packed

inductive Tree
  | leaf
  | hor (l r : Tree)
  | ver (l r : Tree)
  deriving Inhabited

def Tree.test (B m n : ℕ) (p : Terms) (I J : Interval) : Tree → Bool
  | leaf => (transform B m n p I J).ok B m (m*m)
  | hor l r => l.test B m n p I.left J && r.test B m n p I.right J
  | ver l r => l.test B m n p I J.left && r.test B m n p I J.right

theorem Tree.sound {B m n : ℕ} {p : Terms}
    (hp : fit n p = true) {z v : ℝ} {I J : Interval} {t : Tree}
    (h : t.test B m n p I J = true) (hi : I.In z) (hj : J.In v) :
    0 ≤ evalP (chart z v) v p := by
  induction t generalizing I J with
  | leaf => exact positive hp (show (transform B m n p I J).ok B m (m*m) = true from h) hi hj
  | hor l r il ir =>
    rw [test,Bool.and_eq_true] at h
    exact (Interval.split hi).elim (fun h' => il h.1 h' hj) (fun h' => ir h.2 h' hj)
  | ver l r il ir =>
    rw [test,Bool.and_eq_true] at h
    exact (Interval.split hj).elim (fun h' => il h.1 hi h') (fun h' => ir h.2 hi h')

theorem closed_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ico a b, 0 ≤ f t) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  have hs : Ico a b ⊆ {t | (0:ℝ) ≤ f t} := fun t ht => h t ht
  have h' := closure_minimal hs (isClosed_le continuous_const hf)
  rw [closure_Ico hab.ne] at h'
  exact fun _ ht => h' ht

theorem continuous_eval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (p : Terms) :
    Continuous (fun t => evalP (f t) (g t) p) := by
  induction p with
  | nil => simp only [evalP];exact continuous_const
  | cons t p ih =>
    simp only [evalP]
    exact ((continuous_const.mul (hf.pow _)).mul (hg.pow _)).add ih

def unitI : Interval := ⟨0,1,1⟩
def botI : Interval := ⟨-2,-1,1⟩
def topI : Interval := ⟨-1,1,1⟩

theorem on_disk {B m n : ℕ} {p : Terms} {t s : Tree} (hp : fit n p = true)
    (ha : t.test B m n p unitI botI = true)
    (hb : s.test B m n p unitI topI = true)
    (u v : ℝ) (h : u^2+v^2+v ≤ 2) : 0 ≤ evalP (u^2) v p := by
  have hv : v ∈ Icc (-2:ℝ) 1 := by
    constructor
    · by_contra! he; nlinarith [sq_nonneg u]
    · by_contra! he; nlinarith [sq_nonneg u]
  have hu : u^2 ≤ (1-v)*(2+v) := by linarith
  obtain ⟨z,hz,he⟩ : ∃ z ∈ Icc (0:ℝ) 1, u^2 = chart z v := by
    by_cases h' : u^2 = 0
    · exact ⟨0,by simp,by simp [chart,h']⟩
    have hd : 0 < (1-v)*(2+v) := lt_of_lt_of_le ((sq_nonneg u).lt_of_ne (Ne.symm h')) hu
    refine ⟨u^2/((1-v)*(2+v)),⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).mpr hu⟩,?_⟩
    rw [chart,mul_assoc,div_mul_cancel₀ _ hd.ne']
  rw [he]
  refine closed_nonneg (f:=fun y => evalP (chart z y) y p)
    (continuous_eval (f:=fun y => chart z y) (by unfold chart; fun_prop) continuous_id p) (by norm_num) ?_ v hv
  rintro w hw
  refine closed_nonneg (f:=fun x => evalP (chart x w) w p)
    (continuous_eval (f:=fun x => chart x w) (g:=fun _ => w) (by unfold chart;fun_prop) continuous_const p) zero_lt_one ?_ z hz
  intro x hx
  have hi : unitI.In x := by simpa [unitI,Interval.In] using hx
  rcases lt_or_ge w (-1) with hw'|hw'
  · exact Tree.sound hp ha hi (by simpa [botI,Interval.In] using And.intro hw.1 hw')
  exact Tree.sound hp hb hi (by simpa [topI,Interval.In] using And.intro hw' hw.2)

end RankCompetition.NR01.Flux.Packed
