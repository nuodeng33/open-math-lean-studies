module

public import FixedXC.MenuUpper

/-! At the first column count where a given number of dictionaries fails,
one more dictionary always suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC PolygonXC.Dictionary StructureCompetition
variable {n d r w j m : ℕ}

lemma feasible_one (r : ℕ) (hw : 1 ≤ w) (hj : 1 ≤ j) : Feasible r 1 w j := by
  intro m _ A ha _
  obtain ⟨D,σ,a,he⟩ := outputs_mem.mp ((menuValue_zero_iff A _ le_rfl).mp (each_column A ha hw))
  let u : Fin j := ⟨0,hj⟩
  rw [menuValue_zero_iff A _ hj,outputs_mem]
  refine ⟨fun _ => D 0,fun _ => u,a,fun i => ?_⟩
  simpa [Subsingleton.elim (σ i) 0] using he i

lemma Feasible.add {n' j' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (h : Feasible r n w j) (h' : Feasible r n' w j') : Feasible r (n+n') w (j+j') := by
  intro m hm A ha hr
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero n' := ⟨hn'.ne'⟩
  let _ : NeZero (n+n') := ⟨by omega⟩
  let L := A.submatrix id (Fin.castAdd n')
  let R := A.submatrix id (Fin.natAdd n)
  have hl : menuValue L w j = 0 :=
    h m hm L (fun _ _ => ha _ _) ((Matrix.rank_submatrix_le _ _ _).trans hr)
  have hrr : menuValue R w j' = 0 :=
    h' m hm R (fun _ _ => ha _ _) ((Matrix.rank_submatrix_le _ _ _).trans hr)
  obtain ⟨D,u,a,hD⟩ := outputs_mem.mp ((menuValue_zero_iff _ _ hj).mp hl)
  obtain ⟨E,v,b,hE⟩ := outputs_mem.mp ((menuValue_zero_iff _ _ hj').mp hrr)
  rw [menuValue_zero_iff A w (by omega : 1 ≤ j+j'),outputs_mem]
  refine ⟨Fin.append D E, Fin.append (Fin.castAdd j' ∘ u) (Fin.natAdd j ∘ v), Fin.append a b,?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left,Function.comp_apply]
    exact hD i
  | right i =>
    simp only [Fin.append_right,Function.comp_apply]
    exact hE i

theorem menu_critical (hd : 2 ≤ d) (hw : 1 ≤ w) (hj : 1 ≤ j) :
    ∃ n : ℕ, 0 < n ∧ Feasible (d+1) n w j ∧ ¬ Feasible (d+1) (n+1) w j ∧
      Feasible (d+1) (n+1) w (j+1) ∧ (d+1 ≤ n → 4*(d*n) ≤ j*(w+d+1)^2) ∧
      ∀ l, 0 < l → l ≤ n → Feasible (d+1) l w j := by
  classical
  let b := j*(w+d+1)^2
  have ex : ∃ n, 0 < n ∧ ¬ Feasible (d+1) n w j := by
    refine ⟨b+d+1, by omega, fun he => ?_⟩
    have lt := menu_lower hd (by omega) hj he
    change 4 * (d*(b+d+1)) ≤ b at lt
    have h := Nat.le_mul_of_pos_left (b+d+1) (show 0 < d by omega)
    omega
  obtain ⟨hp,hbad⟩ := Nat.find_spec ex
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [he] at hbad
  have hn : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hbad
    exact hbad (feasible_one _ hw hj)
  have hgood (l) (hl : 0 < l) (hle : l ≤ n) : Feasible (d+1) l w j := by
    by_contra hk
    have hmin := Nat.find_min' ex (m := l) ⟨hl,hk⟩
    omega
  have hf := hgood n hn le_rfl
  refine ⟨n,hn,hf,hbad,hf.add hn (by decide) hj le_rfl (feasible_one _ hw le_rfl),?_,hgood⟩
  exact fun hn' => menu_lower hd hn' hj hf

end FixedXC
