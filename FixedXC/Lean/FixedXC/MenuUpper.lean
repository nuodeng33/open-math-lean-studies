module

public import FixedXC.Sublinear
public import FixedXC.MenuLower

/-! Universal width of a finite menu of dictionaries at any fixed ordinary rank.
The row count of the matrix is unconstrained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC PolygonXC.Dictionary
open scoped Matrix
variable {r n k j w m : ℕ}

/-- The same width and menu size work for every matrix of the specified rank bound. -/
def Feasible (r n w j : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ A : Matrix (Fin m) (Fin n) ℝ,
    (∀ i l, 0 ≤ A i l ∧ A i l ≤ 1) → A.rank ≤ r → menuValue A w j = 0

theorem of_width_transpose {A : Matrix (Fin m) (Fin n) ℝ} (h : Width Aᵀ w) : Width A w := by
  obtain ⟨U,hu,hV⟩ := h
  choose V hv he using hV
  exact ⟨V, hv, fun j => ⟨U j, hu j, fun i => (he i j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩⟩

theorem menu_upper [NeZero n] (hj : 1 ≤ j) (hk : n ≤ j*k) (hw : worstRank r k ≤ w) :
    Feasible r n w j := by
  classical
  intro m hm A ha hr
  let _ : NeZero m := ⟨hm.ne'⟩
  let e : Fin n ↪ Fin j × Fin k := (Fin.castLEEmb hk).trans finProdFinEquiv.symm.toEmbedding
  let g := Function.invFun e
  let B (t : Fin j) := A.submatrix id (fun x : Fin k => g (t,x))
  have hB (t) : Width (B t) w := by
    have hpos (i l) : 0 ≤ (B t)ᵀ i l := (ha _ _).1
    have hdim : (B t)ᵀ.rank ≤ r :=
      (Matrix.rank_transpose _).le.trans ((Matrix.rank_submatrix_le _ _ _).trans hr)
    exact of_width_transpose ((nonnegativeRank_attained hpos).pad
      ((nonnegativeRank_le_worstRank hpos hdim).trans hw))
  have hn (t i l) : B t i l ≤ 2 := (ha _ _).2.trans (by norm_num)
  choose D a he using (fun t => normalized (hn t) (hB t))
  rw [menuValue_zero_iff A _ hj, outputs_mem]
  refine ⟨D,fun i => (e i).1, fun i => a (e i).1 (e i).2,fun i => ?_⟩
  rw [he]
  have eq : g (e i) = i := Function.leftInverse_invFun e.injective i
  funext x
  change A x (g (e i)) = A x i
  rw [eq]

theorem menu_lower {d : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n) (hj : 1 ≤ j)
    (hw : Feasible (d+1) n w j) : 4 * (d*n) ≤ j * (w+d+1)^2 := by
  obtain ⟨A,ha,hr,hl⟩ := generic_menu_lower hd hn
  exact hl w j hj (hw _ (Nat.mul_pos (by omega) (by omega)) A ha hr)

/-- The threshold is uniform even when the menu size varies with the problem. -/
theorem sublinear_menu (r s : ℕ) :
    ∃ N, ∀ k ≥ N, ∃ w, s*w ≤ k ∧
      ∀ n j : ℕ, 0 < n → 1 ≤ j → n ≤ j*k → Feasible r n w j := by
  obtain ⟨N,hN⟩ := (economy r).matrix s
  refine ⟨N,fun k hk => ⟨worstRank r k,?_,?_⟩⟩
  · obtain ⟨l,A,ha,hr,he⟩ := worstRank_attained r k
    obtain ⟨v,hv,hw⟩ := hN k hk (Fin l) A ha hr
    rw [← he]
    exact (Nat.mul_le_mul_left _ (nonnegativeRank_le hw)).trans hv
  · intro n j hn hj he
    let _ : NeZero n := ⟨hn.ne'⟩
    exact menu_upper hj he le_rfl

theorem menu_bounds {d : ℕ} (hd : 2 ≤ d) (hn : d+1 ≤ n) (hj : 1 ≤ j) :
    (∀ k w : ℕ, n ≤ j*k → worstRank (d+1) k ≤ w → Feasible (d+1) n w j) ∧
    (∀ w : ℕ, Feasible (d+1) n w j → 4 * (d*n) ≤ j * (w+d+1)^2) := by
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨fun _ _ ht hw => menu_upper hj ht hw, fun _ => menu_lower hd hn hj⟩

end FixedXC
