module

public import LogRank.SpaceLifts

/-!
Choose a minimal generating space for products modulo L. If its
dimension is positive we can arrange that removing one generator
leaves its own square genuinely new, even after small perturbations
of the remaining hyperplane inside the generating space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Filter Topology Module Submodule
variable {X : Type} [Fintype X] {L V P C : Space X} {u : X → ℝ}

def level (L V P : Space X) := L ⊔ P*V

def Fills (L V P : Space X) : Prop := V*V ≤ level L V P

def Least (L V C : Space X) : Prop :=
  C ≤ V ∧ Fills L V C ∧ ∀ D ≤ V, Fills L V D → dim C ≤ dim D

omit [Fintype X] in
theorem least_exists (L V : Space X) : ∃ C, Least L V C := by
  classical
  let T (n : ℕ) := ∃ C ≤ V, Fills L V C ∧ dim C = n
  have h : ∃ n, T n := ⟨_,V,le_rfl,le_sup_right,rfl⟩
  obtain ⟨C,hc,hf,he⟩ := Nat.find_spec h
  exact ⟨C,hc,hf,fun D hd hD => he.le.trans (Nat.find_min' h ⟨D,hd,hD,rfl⟩)⟩

omit [Fintype X] in
theorem extend_le (hp : P ≤ V) (hu : u ∈ V) : P ⊔ line u ≤ V :=
  sup_le hp ((span_singleton_le_iff_mem _ _).mpr hu)

theorem dim_extend (P : Space X) (u : X → ℝ) : dim (P ⊔ line u) ≤ dim P + 1 := by
  apply (dim_sup _ _).trans
  apply Nat.add_le_add_left
  unfold line dim
  simpa using finrank_span_le_card (R := ℝ) ({u} : Set (X → ℝ))

omit [Fintype X] in
theorem Fills.eq_level (he : Fills L V C) (hc : C ≤ V) :
    level L V C = L ⊔ V*V :=
  le_antisymm (sup_le_sup le_rfl (prod_le hc le_rfl)) (sup_le le_sup_left he)

theorem open_fill (hp : P ≤ V) (hu : u ∈ V) (he : Fills L V (P ⊔ line u))
    {v : X → ℝ} (hv : v ∈ V) :
    ∀ᶠ t : ℝ in 𝓝 0, Fills L V (P ⊔ line (u+t • v)) := by
  have hh := (Lifts.fixed L).join (((Lifts.fixed P).join
    (Lifts.moving_line u v)).product (Lifts.fixed V))
  filter_upwards [hh.lower] with t ht
  have hw := extend_le hp (V.add_mem hu (V.smul_mem t hv))
  have hx : level L V (P ⊔ line (u+t • v)) ≤ L ⊔ V*V := sup_le_sup
    le_rfl (prod_le hw le_rfl)
  have hd : dim (L ⊔ V*V) ≤ dim (level L V (P ⊔ line (u+t • v))) := by
    rw [← he.eq_level (extend_le hp hu)]
    exact ht
  exact le_sup_right.trans (Submodule.eq_of_le_of_finrank_le hx hd).ge

theorem pivot_choice (hp : P ≤ V) (hn : ¬ Fills L V P)
    (hu : u ∈ V) (he : Fills L V (P ⊔ line u)) :
    ∃ w ∈ V, Fills L V (P ⊔ line w) ∧ w^2 ∉ level L V P := by
  by_contra! h
  apply hn
  apply of_squares
  intro v hv
  apply square_from_near (u := u)
  filter_upwards [open_fill hp hu he hv] with t ht
  exact h _ (V.add_mem hu (V.smul_mem t hv)) ht

/-- Select a hyperplane of maximum product dimension among
the hyperplanes extendible to an optimal space. -/
def Ready (L V P : Space X) (n : ℕ) : Prop :=
  P ≤ V ∧ dim P ≤ n ∧ ∃ u ∈ V, Fills L V (P ⊔ line u)

theorem best_partial (L V : Space X) (n : ℕ) (h : ∃ P, Ready L V P n) :
    ∃ P, Ready L V P n ∧
      ∀ Q, Ready L V Q n → dim (level L V Q) ≤ dim (level L V P) := by
  classical
  let G (k : ℕ) := ∃ P, Ready L V P n ∧ dim (level L V P) = k
  have hd (P : Space X) : dim (level L V P) ≤ Fintype.card X := by
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi]
  obtain ⟨P,hp⟩ := h
  obtain ⟨U,hu,he⟩ := Nat.findGreatest_spec (hd P)
    (show G (dim (level L V P)) from ⟨P,hp,rfl⟩)
  exact ⟨U,hu,fun Q hq => (Nat.le_findGreatest (hd Q)
    (show G (dim (level L V Q)) from ⟨Q,hq,rfl⟩)).trans_eq he.symm⟩

def Pivot (L V P : Space X) (u : X → ℝ) : Prop :=
  P ≤ V ∧ u ∈ V ∧ Least L V (P ⊔ line u) ∧ u^2 ∉ level L V P ∧
    ∀ Q ≤ V, dim Q ≤ dim P → Q ⊔ line u = P ⊔ line u →
      dim (level L V Q) ≤ dim (level L V P)

theorem pivot_exists (L V : Space X) :
    Least L V ⊥ ∨ ∃ P u, Pivot L V P u := by
  obtain ⟨C,hc,hf,hm⟩ := least_exists L V
  by_cases h : dim C = 0
  · rw [show C = ⊥ from Submodule.finrank_eq_zero.mp h] at hc hf hm
    exact Or.inl ⟨hc,hf,hm⟩
  right
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < dim C by omega)
  have hz : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have hl : line x.val ≤ C := (span_singleton_le_iff_mem _ _).mpr x.property
  obtain ⟨B,hb,hd⟩ := difference hl
  rw [sup_comm] at hb
  rw [show dim (line x.val) = 1 from finrank_span_singleton hz] at hd
  have h0 : Ready L V B (dim C-1) :=
    ⟨le_sup_left.trans (hb.le.trans hc),by omega,x.val,hc x.property,hb.symm ▸ hf⟩
  obtain ⟨P,⟨hp,hp',u,hu,he⟩,hmax⟩ := best_partial L V _ ⟨B,h0⟩
  have hn : ¬ Fills L V P := fun h => by have := hm P hp h; omega
  obtain ⟨w,hw,hw',hs⟩ := pivot_choice hp hn hu he
  refine ⟨P,w,hp,hw,⟨extend_le hp hw,hw',?_⟩,hs,?_⟩
  · intro D hd ht
    exact (dim_extend P w).trans ((show dim P+1 ≤ dim C by omega).trans (hm D hd ht))
  intro Q hq hdim heq
  exact hmax Q ⟨hq,hdim.trans hp',w,hw,by rwa [heq]⟩

end LogRank.Paired
