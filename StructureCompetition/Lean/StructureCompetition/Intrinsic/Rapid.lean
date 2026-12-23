module

public import StructureCompetition.Intrinsic.ProperModel

/-! Uniform estimates along rapidly decreasing positive chains. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry Polynomial
open scoped Polynomial
abbrev Chain (n : ℕ) := Fin n → ℝ
variable {n N K : ℕ}

def front (x : Chain (n+1)) : Chain n := fun i => x i.castSucc
def drop (x : Chain (n+1)) : Chain n := fun i => x i.succ
def last (x : Chain (n+1)) := x (Fin.last n)

def Rapid (N : ℕ) (x : Chain (n+1)) :=
  (∀ i, 0 < x i ∧ x i ≤ 1) ∧ ∀ i : Fin n, x i.succ ≤ x i.castSucc ^ N

lemma continuous_front : Continuous (front (n := n)) := continuous_pi fun _ => continuous_apply _
lemma continuous_drop : Continuous (drop (n := n)) := continuous_pi fun _ => continuous_apply _
lemma continuous_last : Continuous (last (n := n)) := continuous_apply _

lemma Rapid.mono {x : Chain (n+1)} (h : Rapid N x) (le : K ≤ N) : Rapid K x :=
  ⟨h.1,fun i => (h.2 i).trans (pow_le_pow_of_le_one (h.1 _).1.le (h.1 _).2 le)⟩

lemma Rapid.init {x : Chain (n+2)} (h : Rapid N x) : Rapid N (front x) :=
  ⟨fun i => h.1 i.castSucc,fun i => h.2 i.castSucc⟩

lemma Rapid.step {x : Chain (n+2)} (h : Rapid N x) :
    last x ≤ last (front x)^N := h.2 (Fin.last n)

lemma Rapid.bounds {x : Chain (n+1)} (h : Rapid N x) : 0 < last x ∧ last x ≤ 1 := h.1 _

variable {E : Type}

def LowerAt (N : ℕ) (f : E × Chain n → ℝ) (p : E) :=
  ∀ᶠ z in 𝓝 (0 : Chain (n+1)), Rapid N z → last z ^ N ≤ |f (p,drop z)|

def Uniform (f : E × Chain n → ℝ) :=
  ∃ N : ℕ, 0 < N ∧ ∀ p : E, (∀ x, f (p,x) = 0) ∨ LowerAt N f p

theorem LowerAt.mono {p : E} {f : E × Chain n → ℝ} (h : LowerAt K f p) (le : K ≤ N) :
    LowerAt N f p := by
  filter_upwards [h] with z hz he
  exact (pow_le_pow_of_le_one he.bounds.1.le he.bounds.2 le).trans (hz (he.mono le))

end PowerEstimate

namespace PowerEstimate
open RealProjection SemiGeometry Polynomial
open scoped Polynomial
variable {n N K : ℕ} {E : Type}

lemma dominate {s t a b : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (ht : 0 < t) (le : t ≤ s^(K+1))
    (hb : s^K ≤ |b|) (small : s*(1+|a|) ≤ 1) :
    t^(N+1) ≤ |t*a+b| := by
  have h₁ : t ≤ 1 := le.trans (pow_le_one₀ hs.le hs')
  have h₂ := mul_le_mul_of_nonneg_left small (pow_nonneg hs.le K)
  have h₃ := mul_le_mul_of_nonneg_right le (show 0 ≤ 1+|a| by positivity)
  have h₄ := abs_add_le (t*a+b) (-(t*a))
  rw [pow_succ] at h₃
  rw [show t*a+b+ -(t*a) = b by ring,abs_neg,abs_mul,abs_of_pos ht] at h₄
  have le' := pow_le_pow_of_le_one ht.le h₁ (show 1 ≤ N+1 by omega)
  rw [pow_one] at le'
  refine le'.trans ?_
  linarith only [h₂,h₃,h₄,hb]

theorem base_case (f : E × Chain 0 → ℝ) : Uniform f := by
  refine ⟨1,one_pos,fun p => ?_⟩
  by_cases hz : f (p,0) = 0
  · exact Or.inl (fun x => by rw [Subsingleton.elim x 0];exact hz)
  right
  have h : last (0 : Chain 1) < |f (p,0)| := abs_pos.mpr hz
  have near := continuous_last.continuousAt.eventually (gt_mem_nhds h)
  filter_upwards [near] with z he _
  rw [pow_one,Subsingleton.elim (drop z) 0]
  exact le_of_lt he

end PowerEstimate

end
end StructureCompetition.Intrinsic
