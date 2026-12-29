module

public import LogRank.SlotMenuOne

/-! One policy per group of row coordinates suffices for every pair of addresses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.SlotMenu
open Finset Matrix SlotMove PairBlock
open scoped Classical

variable {D : Type} {m j h k : ℕ} {t : ℝ}

private def mask (e : Fin h → Fin m) (D : Type) :
    Matrix (Words m D) (Words h D) ℝ :=
  Matrix.of fun x => Pi.single (x ∘ e) 1

private theorem mask_dot [Fintype D] (e : Fin h → Fin m) (x u : Words m D) :
    mask e D x ⬝ᵥ mask e D u = if x ∘ e = u ∘ e then 1 else 0 := by
  change (Pi.single (x ∘ e) (1 : ℝ)) ⬝ᵥ Pi.single (u ∘ e) 1 = _
  rw [dotProduct_single,mul_one,Pi.single_apply]
  simp only [eq_comm]

private def groupPolicy [Fintype D] (e : Fin h → Fin m)
    (hd : Fintype.card D ^ h ≤ 2^k) : Policy (Words m D) (Words m D) k where
  I := Words h D
  J := Unit
  P := mask e D
  Q := oneColumn (Words m D)
  unitP := fun x => by rw [mask_dot,ite_eq_left rfl]
  unitQ := fun y => one_dot y y
  boundP := (rank_le_card_width _).trans (by simpa [Words,Fintype.card_fun] using hd)
  boundQ := one_rank _ _

private theorem group_attains [Fintype D] (G : D → D → ℝ)
    (hg : ∀ i j, (G i j)^2 = 1) (e : Fin h → Fin m)
    (hd : Fintype.card D ^ h ≤ 2^k) (ht : 1 ≤ t) (p : Fin m) (r : Fin h) :
    query G p (e r) ∈ attainable t (groupPolicy e hd) := by
  change Lift (query G p (e r)) (mask e D) (oneColumn (Words m D)) t
  let A (u : Words m D) : Matrix (Words m D) (Words h D) ℝ :=
    Matrix.of fun _ => mask e D u
  let B (y : Words m D) : Matrix (Words m D) (Words h D) ℝ :=
    Matrix.of fun x => G (x (e r)) (y p) • mask e D x
  refine ⟨Words h D,inferInstance,A,B,?_,?_,?_⟩
  · intro u v
    change mask e D u ⬝ᵥ mask e D u ≤ t
    rwa [mask_dot,ite_eq_left rfl]
  · intro y x
    change (G (x (e r)) (y p) • mask e D x) ⬝ᵥ (G (x (e r)) (y p) • mask e D x) ≤ t
    rwa [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,hg,
      one_mul,mask_dot,ite_eq_left rfl]
  intro u y v x
  change mask e D u ⬝ᵥ (G (x (e r)) (y p) • mask e D x) =
    G (u (e r)) (y p) * (oneColumn _ v ⬝ᵥ oneColumn _ y) * (mask e D x ⬝ᵥ mask e D u)
  rw [one_dot,mul_one,dotProduct_smul,smul_eq_mul,dotProduct_comm (mask e D u),mask_dot]
  split
  next hx =>
    have hh : x (e r) = u (e r) := congrFun hx r
    rw [hh]
  simp

theorem cover [Fintype D] [Nonempty D] (G : D → D → ℝ)
    (hg : ∀ i j, (G i j)^2 = 1) (hm : 0 < m) (hs : m ≤ j*h)
    (hd : Fintype.card D ^ h ≤ 2^k) (ht : 1 ≤ t) :
    ∃ C : Finset (Policy (Words m D) (Words m D) k), C.Nonempty ∧ C.card ≤ j ∧
      ∀ p q : Fin m, ∃ a ∈ C, query G p q ∈ attainable t a := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ Fin j × Fin h) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let g (b : Fin j) (r : Fin h) := Function.invFun e (b,r)
  let policy (b : Fin j) := groupPolicy (g b) hd
  refine ⟨univ.image policy,⟨_,mem_image_of_mem policy (mem_univ (e ⟨0,hm⟩).1)⟩,
    card_image_le.trans (by simp),?_⟩
  intro p q
  refine ⟨_,mem_image_of_mem policy (mem_univ (e q).1),?_⟩
  have he : g (e q).1 (e q).2 = q := Function.leftInverse_invFun e.injective q
  have hp := group_attains G hg (g (e q).1) hd ht p (e q).2
  rw [he] at hp
  exact hp

end LogRank.SlotMenu
