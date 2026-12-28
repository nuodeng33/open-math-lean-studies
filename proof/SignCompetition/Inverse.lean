module

public import SignCompetition.Coordinates
public import SignCompetition.Nodes
public import SignCompetition.Centered

/-!
Inverse data are read from the output alone. Two closed conditions,
the discriminant and reconstruction of the two restrictions, therefore
hold on the full-degree part of the closure, including limits of
unbounded coefficient sequences.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget Filter Topology

namespace SignCompetition.Four
open Coordinates

variable {b : ℝ}

def lead (hb : b < 1) (u : Trace b) : ℝ := (interpolate hb u).coeff 16

def shift (hb : b < 1) (u : Trace b) : ℝ :=
  (interpolate hb u).coeff 15 / (16 * lead hb u)

def data (hb : b < 1) (u : Trace b) : Vec :=
  fun j => (taylor (-shift hb u) (interpolate hb u)).coeff j / lead hb u

theorem lead_cont (hb : b < 1) : Continuous (lead hb) :=
  continuous_read_coeff hb _

theorem shift_cont {hb : b < 1} {u : Trace b} (hl : lead hb u ≠ 0) :
    ContinuousAt (shift hb) u :=
  (continuous_read_coeff hb 15).continuousAt.div
    (continuousAt_const.mul (lead_cont hb).continuousAt) (mul_ne_zero (by norm_num) hl)

theorem data_cont {hb : b < 1} {u : Trace b} (hl : lead hb u ≠ 0) :
    ContinuousAt (data hb) u :=
  continuousAt_pi.mpr fun j => (continuous_shifted_coeff hb continuousAt_id
    (shift_cont hl).neg j).div (lead_cont hb).continuousAt hl

theorem read_shape (hb : b < 1) {p : Poly} (hd : p.natDegree ≤ 16)
    {l a : ℝ} {h : Top} {r : Low} {α v w z : ℝ} (hl : l ≠ 0)
    (he : ∀ x : ℝ, p.eval x = l * shape h r α v w z (x+a)) :
    lead hb (view b p) = l ∧ shift hb (view b p) = a ∧
    data hb (view b p) = expansion h r α v w z := by
  obtain ⟨ht, ht'⟩ := top_pair he
  have h₁ : lead hb (view b p) = l := by rw [lead, interpolate_view hb hd, ht]
  have h₂ : shift hb (view b p) = a := by
    rw [shift, interpolate_view hb hd, h₁, ht', mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hl)]
  refine ⟨h₁, h₂, ?_⟩
  funext j
  rw [data, h₁, h₂, interpolate_view hb hd, translate he, taylor_mul, taylor_C,
    taylor_taylor, neg_add_cancel, taylor_zero, coeff_C_mul, mul_div_cancel_left₀ _ hl]
  by_cases hj : j < 17
  · exact coeff_poly _ hj
  rw [coeff_eq_zero_of_natDegree_lt ((poly_bound _).trans_lt (by omega))]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  rw [Nat.add_comm]
  rfl

def discr (c : Vec) := (Z c)^2 + 2 * alpha c * (V c * W c)

def reconstructed (hb : b < 1) (u : Trace b) (x : ℝ) :=
  let c := data hb u
  lead hb u * shape (topOf c) (lowOf c) (alpha c) (V c) (W c) (Z c) (x + shift hb u)

theorem discr_cont : Continuous discr := by
  unfold discr
  fun_prop

theorem reconstructed_cont {hb : b < 1} {u : Trace b} (hl : lead hb u ≠ 0) (x : ℝ) :
    ContinuousAt (fun y => reconstructed hb y x) u := by
  have h₁ := shift_cont hl
  have h₂ := data_cont hl
  have h₃ := (lead_cont hb).continuousAt (x := u)
  unfold reconstructed shape high low
  fun_prop

structure RegularValues (hb : b < 1) (u : Trace b) : Prop where
  nonneg : 0 ≤ discr (data hb u)
  exact_on : ∀ x : Icc b 1, u x = (reconstructed hb u x.val, reconstructed hb u (-x.val))

theorem regular_values {hb : b < 1} {u : Trace b} (hu : u ∈ range (output 4 b))
    (hl : lead hb u ≠ 0) : RegularValues hb u := by
  obtain ⟨q, rfl⟩ := hu
  have hq := program_feasible 4 q
  have hd : (program 4 q).natDegree ≤ 16 := hq.bound
  rw [lead, output, interpolate_view hb hd] at hl
  obtain ⟨a, h, r, α, e, F, G, he⟩ := full_model hq hl
  obtain ⟨h₁, h₂, h₃⟩ := read_shape hb hd hl (show ∀ x, (program 4 q).eval x =
      (program 4 q).coeff 16 * shape h r α (-2*e*F) (-2*e*G) (α*e^2-2*F*G) (x+a) from he)
  obtain ⟨dh, dr, dα, dv, dw, dz⟩ :=
    decode h r α (-2*e*F) (-2*e*G) (α*e^2-2*F*G)
  constructor
  · rw [output, h₃, discr, dz, dα, dv, dw]
    convert sq_nonneg (α*e^2+2*F*G) using 1
    ring
  · intro x
    have hf (t : ℝ) : (program 4 q).eval t = reconstructed hb (view b (program 4 q)) t := by
      simp only [reconstructed, h₁, h₂, h₃, dh, dr, dα, dv, dw, dz]
      exact he t
    exact Prod.ext (hf _) (hf _)

theorem closure_values {hb : b < 1} {u : Trace b} (hu : u ∈ closure (range (output 4 b)))
    (hl : lead hb u ≠ 0) : RegularValues hb u := by
  let t := 𝓝[range (output 4 b)] u
  have : t.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  have hm : ∀ᶠ v in t, RegularValues hb v := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((lead_cont hb).continuousAt.eventually_ne hl)] with v hv hvl
    exact regular_values hv hvl
  constructor
  · exact ge_of_tendsto (((discr_cont.continuousAt.comp (data_cont hl)).tendsto).mono_left
      (show t ≤ 𝓝 u from nhdsWithin_le_nhds)) (hm.mono fun v hv => hv.nonneg)
  · intro x
    have hL : ContinuousAt (fun v : Trace b => v x) u := continuousAt_id.eval continuousAt_const
    have hR : ContinuousAt (fun v => (reconstructed hb v x.val, reconstructed hb v (-x.val))) u :=
      (reconstructed_cont hl _).prodMk_nhds (reconstructed_cont hl _)
    exact tendsto_nhds_unique_of_eventuallyEq
      (hL.tendsto.mono_left (show t ≤ 𝓝 u from nhdsWithin_le_nhds))
      (hR.tendsto.mono_left nhdsWithin_le_nhds) (hm.mono fun _ hv => hv.exact_on x)

end SignCompetition.Four
