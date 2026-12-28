module

public import AIndexGeometry.Face

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]
theorem seg_eval (a b : ℝ) (s : I) : seg a b s = linear a b s := rfl

theorem path_increment_homotopy (H : C(I × I, AddCircle p))
    (h₀ : ∀ s : I, H (s,0)=H (0,0)) (h₁ : ∀ s : I, H (s,1)=H (0,1)) (s t : I) :
    increment (vertical H s) = increment (vertical H t) := by
  obtain ⟨α,ha⟩ := path_lift_exists (vertical H 0)
  have h0 (a : I) : H (0,a) = (α a : AddCircle p) := (congrFun ha a).symm
  let cov := AddCircle.isCoveringMap_coe p
  let L := cov.liftHomotopy H α h0
  have hL (s a : I) : (L (s,a) : AddCircle p) = H (s,a) := congrFun (cov.liftHomotopy_lifts H α h0) (s,a)
  let D : I → ℝ := fun u => L (u,1)-L (u,0)
  have hD : Continuous D := by unfold D; fun_prop
  have he (u : I) : (D u : AddCircle p)=H (0,1)-H (0,0) := by
    change ((L (u,1)-L (u,0) : ℝ):AddCircle p)=_
    rw [AddCircle.coe_sub,hL,hL,h₁,h₀]
  have h := cov.const_of_comp hD (fun a b => (he a).trans (he b).symm) s t
  let ls (u : I) : C(I,ℝ) := ⟨fun a => L (u,a),by fun_prop⟩
  have ee (u : I) : increment (vertical H u) = D u/p :=
    increment_eq _ (ls u) (funext fun a => hL u a)
  rw [ee,ee,h]

def intervalPath (F : ℝ → AddCircle p) {a b : ℝ} (hab : a≤b)
    (hF : ContinuousOn F (Icc a b)) : Path (F a) (F b) where
  toFun u := F (linear a b u)
  continuous_toFun := hF.comp_continuous (by unfold linear; fun_prop) (bend_linear a b hab)
  source' := by rw [linear_zero]
  target' := by rw [linear_one]

theorem interval_increment_split (F : ℝ → AddCircle p) {a b c : ℝ} (hab : a≤b) (hbc : b≤c)
    (hF : ContinuousOn F (Icc a c)) :
    increment (intervalPath F (hab.trans hbc) hF) =
      increment (intervalPath F hab (hF.mono (Icc_subset_Icc le_rfl hbc))) +
      increment (intervalPath F hbc (hF.mono (Icc_subset_Icc hab le_rfl))) := by
  let l : Path a c := seg a c
  let k : Path a c := (seg a b).trans (seg b c)
  have hk (u : I) : k u ∈ Icc a c := by
    change ((seg a b).trans (seg b c)) u ∈ Icc a c
    rw [Path.trans_apply]
    split_ifs
    · apply Set.Icc_subset_Icc le_rfl hbc
      rw [seg_eval,Set.mem_Icc]
      exact bend_linear a b hab _
    · apply Set.Icc_subset_Icc hab le_rfl
      rw [seg_eval,Set.mem_Icc]
      exact bend_linear b c hbc _
  let H : I × I → ℝ := fun su => linear (l su.2) (k su.2) su.1
  have hH : Continuous H := by unfold H linear; fun_prop
  have hm (su : I × I) : H su ∈ Icc a c := linear_bounds (bend_linear a c (hab.trans hbc) su.2) (hk su.2) su.1
  let H' : C(I × I,AddCircle p) := ⟨F ∘ H,hF.comp_continuous hH hm⟩
  have h0 (s : I) : H' (s,0)=H' (0,0) := by
    change F (linear (l 0) (k 0) s) = F (linear (l 0) (k 0) 0)
    rw [Path.source,Path.source]; simp [linear]
  have h1 (s : I) : H' (s,1)=H' (0,1) := by
    change F (linear (l 1) (k 1) s) = F (linear (l 1) (k 1) 0)
    rw [Path.target,Path.target]; simp [linear]
  have e := path_increment_homotopy H' h0 h1 0 1
  have e0 : increment (intervalPath F (hab.trans hbc) hF) = increment (vertical H' 0) := by
    apply increment_congr
    intro u
    change F (linear a c u)=F (linear (l u) (k u) 0)
    rw [linear_zero];rfl
  have e1 : increment ((intervalPath F hab (hF.mono (Icc_subset_Icc le_rfl hbc))).trans
      (intervalPath F hbc (hF.mono (Icc_subset_Icc hab le_rfl)))) = increment (vertical H' 1) := by
    apply increment_congr
    intro u
    change ((intervalPath F hab _).trans (intervalPath F hbc _)) u = F (linear (l u) (k u) 1)
    rw [linear_one]
    unfold k
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> rfl
  rw [increment_trans] at e1
  exact e0.trans (e.trans e1.symm)

theorem interval_increment_chain (F : ℝ → AddCircle p) (X : ℕ → ℝ)
    (hm : Monotone X) (n : ℕ) (hF : ContinuousOn F (Icc (X 0) (X n))) :
    increment (intervalPath F (hm (Nat.zero_le n)) hF) =
      ∑ i ∈ (range n).attach, increment (intervalPath F (hm (Nat.le_succ ↑i))
        (hF.mono (Icc_subset_Icc (hm (Nat.zero_le ↑i)) (hm (Nat.succ_le_iff.mpr (mem_range.mp i.property)))))) := by
  classical
  let e (i : ℕ) : ℝ := if hi : i<n then increment (intervalPath F (hm (Nat.le_succ i))
      (hF.mono (Icc_subset_Icc (hm (Nat.zero_le i)) (hm (Nat.succ_le_iff.mpr hi))))) else 0
  have aux (k : ℕ) (hk : k≤n) : increment (intervalPath F (hm (Nat.zero_le k))
      (hF.mono (Icc_subset_Icc le_rfl (hm hk)))) = ∑ i ∈ range k, e i := by
    induction k with
    | zero =>
      rw [sum_range_zero]
      have he : increment (intervalPath F (hm (Nat.zero_le 0))
          (hF.mono (Icc_subset_Icc le_rfl (hm hk)))) = increment (Path.refl (F (X 0))) := by
        apply increment_congr
        intro u
        change F (linear (X 0) (X 0) u) = F (X 0)
        simp [linear]
      rw [he,increment_refl]
    | succ k ih =>
      rw [sum_range_succ]
      have hs := interval_increment_split F (hm (Nat.zero_le k)) (hm (Nat.le_succ k))
        (hF.mono (Icc_subset_Icc le_rfl (hm hk)))
      rw [hs,← ih (Nat.le_of_succ_le hk)]
      unfold e
      rw [dite_eq_left (Nat.lt_of_succ_le hk)]
  have h := aux n le_rfl
  rw [h,← sum_attach]
  apply sum_congr rfl
  intro i hi
  unfold e
  rw [dite_eq_left (mem_range.mp i.property)]
end
end MultiplicationBudget.AIndexGeometry
