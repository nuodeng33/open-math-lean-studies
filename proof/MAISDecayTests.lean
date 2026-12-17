module

public import MAISDecayTangent
public import MAISDecaySigns

@[expose] public section

/-! Convert per-detector probability and first-moment tests into the
physical basin condition; no condition on trajectories occurs here. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical
variable {J : Type} [Fintype J] {C : J → Cell} {f : S5 → ℝ} {r : ℝ}

def prior (f : S5 → ℝ) (s : S5) := Real.exp (f s) / rowMass f

theorem prior_total (f : S5 → ℝ) : ∑ s, prior f s = 1 := by
  simp only [prior,← Finset.sum_div]
  exact div_self (rowMass_pos _).ne'

def lawRow (f : S5 → ℝ) (a b c : S5) :=
  prior f (error a b c) - (if a*b = c then 1 else 0)

theorem lawRow_apply (a b : S5) {u : S5 → ℝ} (hu : ∀ c, u c = f (error a b c)) (z : S5 → ℝ) :
    rowDelta u z (a*b) = ∑ c, lawRow f a b c * z c := by
  have hm : (∑ c, Real.exp (u c)) = rowMass f := by
    apply Fintype.sum_equiv (errorEquiv a b)
    exact fun c => congrArg Real.exp (hu c)
  rw [rowDelta,hm]
  simp only [hu,lawRow,prior,sub_mul,Finset.sum_sub_distrib,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,div_mul_eq_mul_div,
    ← Finset.sum_div]

theorem lawRow_sum (f : S5 → ℝ) (a b : S5) : ∑ c, lawRow f a b c = 0 := by
  have ht := Fintype.sum_equiv (errorEquiv a b) (fun c => prior f (error a b c))
    (prior f) (fun _ => rfl)
  simp [lawRow,Finset.sum_sub_distrib,ht,prior_total]

namespace Cell

def mass (j : Cell) (f : S5 → ℝ) (a b : S5) :=
  ∑ s, if j.D (a*s*b) then prior f s else 0

def moment (j : Cell) (f : S5 → ℝ) (c : S5) :=
  ∑ a, ∑ b, if j.A a ∧ j.B b then lawRow f a b c else 0

theorem weighted (j : Cell) (f : S5 → ℝ) (a b : S5) :
    (∑ c, lawRow f a b c * j.w c) =
      j.h * j.L * (j.mass f a b - if j.D (a*b) then 1 else 0) := by
  have hl (c) : lawRow f a b c * j.w c =
      j.h*j.L*((if j.D c then lawRow f a b c else 0)-j.q*lawRow f a b c) := by
    unfold w dir
    split_ifs <;> ring
  simp only [hl,← Finset.mul_sum,Finset.sum_sub_distrib,lawRow_sum,mul_zero,sub_zero]
  have hu : j.mass f a b = ∑ c, if j.D c then prior f (error a b c) else 0 := by
    symm
    apply Fintype.sum_equiv (errorEquiv a b)
    intro c
    change _ = if j.D (a*error a b c*b) then prior f (error a b c) else 0
    rw [show a*error a b c*b = c by simp [error,mul_assoc]]
  rw [hu]
  have hr (c) : (if j.D c then lawRow f a b c else 0) =
      (if j.D c then prior f (error a b c) else 0) -
        (if a*b = c then (if j.D (a*b) then (1:ℝ) else 0) else 0) := by
    by_cases h : a*b = c
    · subst c; simp [lawRow]; split_ifs <;> simp
    · simp [lawRow,h]
  simp only [hr, Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- u below denotes the probability of *missing* the designated cell. -/
structure Tests (j : Cell) (f : S5 → ℝ) (r u : ℝ) : Prop where
  reg : j.Regular
  pos : 0 < u
  rate : j.q^2*j.L*u = 240*r
  output : ∀ c, j.moment f c = -(2*r)*120^2 * j.d c
  active : ∀ a b, j.A a → j.B b → j.D (a*b) ∧ j.mass f a b = 1-u
  mixed : ∀ a b, j.u a + j.v b = 0 → ¬j.D (a*b) ∧ j.q*u < j.mass f a b

end Cell

theorem tested_balance {u : J → ℝ} (hs : ∀ j, (C j).Tests f r (u j))
    (hf : realizes (network C) f) : Balance C r := by
  have hv (a b c) : scores C (initial C) a b c = f (error a b c) := by
    rw [← (initial_scores (fun j => (hs j).reg)).1]; exact hf _ _ _
  intro x
  have h (j : J) (c : S5) :
      (∑ a, ∑ b, lawRow f a b c *
        (if (C j).A a ∧ (C j).B b then x j c else 0)) =
        -(2*r)*120^2 * (C j).d c * x j c := by
    rw [← (hs j).output c]
    simp [Cell.moment,Finset.sum_mul,ite_mul,mul_ite]
  unfold dataGrad tableMean
  simp only [fun a b => lawRow_apply (f:=f) a b (hv a b),order_s5,Nat.cast_ofNat]
  change (∑ a, ∑ b, ∑ c, lawRow f a b c *
    (∑ j, if (C j).A a ∧ (C j).B b then x j c else 0)) / 120^2 = _
  simp only [Finset.mul_sum]
  rw [div_eq_iff (by norm_num : (120:ℝ)^2 ≠ 0)]
  let w := fun a b c j => lawRow f a b c * (if (C j).A a ∧ (C j).B b then x j c else 0)
  have he : (∑ a, ∑ b, ∑ c, ∑ j, w a b c j) = ∑ j, ∑ c, ∑ a, ∑ b, w a b c j := by
    have h1 (a b) : (∑ c, ∑ j, w a b c j) = ∑ j, ∑ c, w a b c j := Finset.sum_comm
    have h2 (a) : (∑ b, ∑ j, ∑ c, w a b c j) = ∑ j, ∑ b, ∑ c, w a b c j := Finset.sum_comm
    have h3 (j a) : (∑ b, ∑ c, w a b c j) = ∑ c, ∑ b, w a b c j := Finset.sum_comm
    simp_rw [h1,h2,h3]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he]
  simp only [w,h,reference,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem tested_geometry {u : J → ℝ} (hs : ∀ j, (C j).Tests f r (u j))
    (hf : realizes (network C) f) (hr : 0 < r) : localGeometry r C := by
  have hc := fun j => (hs j).reg
  have hv (a b c) : scores C (initial C) a b c = f (error a b c) := by
    rw [← (initial_scores hc).1]; exact hf _ _ _
  have hg (j a b) : gateCost C j a b = (C j).h * (C j).L *
      ((C j).mass f a b - if (C j).D (a*b) then 1 else 0) := by
    rw [gateCost,lawRow_apply a b (hv a b),Cell.weighted]
  let b := fun j => (C j).h * (C j).L * u j
  have hh : Signs C r b := by
    refine ⟨fun j => mul_pos (mul_pos ((C j).hpos (hc j).good)
      ((C j).Lpos (hc j).good)) (hs j).pos,fun j => ?_,fun j a d ha hd => ?_,fun j a d h => ?_⟩
    · rw [← (hs j).rate]
      unfold b
      ring
    · obtain ⟨hp,hq⟩ := (hs j).active _ _ ha hd
      rw [hg,if_pos hp,hq]
      unfold b
      ring
    · obtain ⟨hp,hq⟩ := (hs j).mixed _ _ h
      rw [hg,if_neg hp,sub_zero]
      unfold b
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hq (mul_pos ((C j).hpos (hc j).good) ((C j).Lpos (hc j).good))
  have hb := tested_balance hs hf
  obtain ⟨δ,hδ,hsharp⟩ := hh.sharp hb hc
  exact hb.geometry hc hr hδ hsharp

#print axioms tested_balance
#print axioms tested_geometry
end
end MAIS.CosetSelection
