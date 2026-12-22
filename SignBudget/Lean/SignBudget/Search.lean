module

public import SignBudget.Existence

@[expose] public section

/-!
# A specified positive rational quotient, selected without the gap

For a canonical choice of the coefficients, enumerate integer codes for
finite rational tables. Each test is finite, and an accepted code exists.
Only the proof of termination uses the endpoint asymptotics. The
manuscript also gives a direct way of constructing a passing table.
-/

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Certificate

namespace Data

abbrev Code := Σ j : ℕ, ℕ × ℕ × ℕ × ℕ × ℚ × (Fin (j+1) → ℚ)

def pack (d : Data) : Code := ⟨d.J,d.p,d.v,d.w,d.D,d.r,d.sample⟩

def unpack (c : Code) : Data :=
  let ⟨j,p,v,w,D,r,s⟩ := c
  ⟨p,v,w,D,j,r,s⟩

def read (n : ℕ) : Data :=
  unpack ((Encodable.decode (α := Code) n).getD ⟨0,0,0,0,0,0,fun _ => 0⟩)

theorem decode_pack (d : Data) : read (Encodable.encode d.pack) = d := by
  rw [read,Encodable.encodek]
  rfl

instance safeDec (f : Poly) (z : ℝ) : Decidable (safe f z) := by
  unfold safe
  infer_instance

instance nodeDec (m p v w : ℕ) (r b x : ℝ) : Decidable (atNode m p v w r b x) := by
  unfold atNode
  infer_instance

/-- A comparison and polynomial-sign test on a finite code. -/
def passes (m : ℕ) (R : ℝ) (d : Data) : Bool :=
  decide (
    1 < R ∧ 0 < d.p ∧ 0 < d.v ∧
    1 ≤ exponent d.v d.w ∧ exponent d.v d.w ≤ (2:ℝ)^m ∧
    mass m d.p ≤ R^(2*d.p) ∧ 1 < (d.r:ℝ) ∧
    weightFactor m d + (d.mesh-1) ≤ R ∧
    0 < d.D ∧ 2 * weightFactor m d ≤ d.mesh^d.D ∧
    8*(weightFactor m d)^2 ≤ (d.mesh-1)*d.mesh^d.D ∧
    (∀ j : Fin (d.J+1), atNode m d.p d.v d.w R (d.b j.val) (Bell.node d.r j.val)) ∧
    safe (line m d.p d.v d.w (d.b d.J)) (Bell.node d.r d.J) ∧
    safe (line m d.p d.v d.w (d.b d.J / R)) (Bell.node d.r d.J))

theorem passes_iff (m : ℕ) (R : ℝ) (d : Data) :
    passes m R d = true ↔ Valid m R d := by
  rw [passes,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,u,v,w⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l,fun t ht => u ⟨t,Nat.lt_succ_of_le ht⟩,v,w⟩
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,u,v,w⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l,fun t => u t.val (Nat.le_of_lt_succ t.isLt),v,w⟩

theorem has_code (m : ℕ) {R : ℝ} (hR : 1 < R) :
    ∃ n, passes m R (read n) = true := by
  obtain ⟨d,hd,_⟩ := exists_valid m hR
  exact ⟨Encodable.encode d.pack,by rw [decode_pack, passes_iff]; exact hd⟩

def select (m : ℕ) {R : ℝ} (hR : 1 < R) : Data :=
  read (Nat.find (has_code m hR))

theorem select_valid (m : ℕ) {R : ℝ} (hR : 1 < R) :
    Valid m R (select m hR) :=
  (passes_iff _ _ _).mp (Nat.find_spec (has_code m hR))

end Data
end SignBudget.Certificate

namespace SignBudget.MF01
open Certificate

def tolerance (m : ℕ) := 1 + ((2:ℝ)^m)⁻¹

theorem tolerance_gt (m : ℕ) : 1 < tolerance m :=
  lt_add_of_pos_right _ (by positivity)

/-- All parameters are selected before the gap is given. -/
def table (m : ℕ) := Data.select m (tolerance_gt m)

theorem table_valid (m : ℕ) : (table m).Valid m (tolerance m) :=
  Data.select_valid m (tolerance_gt m)

def positiveScale (m : ℕ) (δ : ℝ) := (table m).formula (1-δ)

theorem positive_pair (m : ℕ) :
    Bell.PositivePair (((table m).J+1)*(2*(table m).D)-1) (table m).P (table m).Q :=
  (table_valid m).positive_pair

theorem positive_bound (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h₁ : δ < 1) :
    positiveScale m δ / optimal m δ ∈
      Icc ((1 + ((2:ℝ)^m)⁻¹)^8)⁻¹ ((1 + ((2:ℝ)^m)⁻¹)^8) := by
  rw [optimal_eq m hd h₁]
  simpa only [positiveScale,tolerance,sub_sub_cancel] using
    (table_valid m).sound (sub_pos.mpr h₁) (by linarith)

theorem positive_tendsto :
    TendstoUniformlyOn (fun m δ => positiveScale m δ / optimal m δ)
      (fun _ => (1:ℝ)) atTop (Ioo 0 1) := by
  have hg : Tendsto (fun m : ℕ => ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h : Tendsto (fun m => tolerance m ^ 8) atTop (𝓝 1) := by
    simpa only [tolerance,add_zero,one_pow] using (hg.const_add 1).pow 8
  have h' : Tendsto (fun m => (tolerance m ^ 8)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using h.inv₀ one_ne_zero
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [h.eventually_lt_const (show (1:ℝ)<1+ε by linarith),
    h'.eventually_const_lt (show (1:ℝ)-ε<1 by linarith)] with m hm hm'
  intro δ hδ
  obtain ⟨hl,hu⟩ := positive_bound m hδ.1 hδ.2
  unfold tolerance at hm hm'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end SignBudget.MF01
