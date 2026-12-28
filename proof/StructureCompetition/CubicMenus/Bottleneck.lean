module

public import StructureCompetition.CubicMenus.BottleneckOptima
public import StructureCompetition.CubicMenus.BottleneckPrivate
public import StructureCompetition.CubicMenus.BottleneckPresentations

/-!
# Increasing paths for cubic menus

An explicit path visits one or more counts in strictly increasing order.
Its cost is the largest among the reflected initial cost, the final cost
and the costs of successive pairs. The number of visited counts is the
menu size. This gives an attained minimum in the original matrix game.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t b : ℝ}

/-- A nonempty strictly increasing list of cut positions. -/
structure CutPath (n : ℕ) where
  length : ℕ
  pos : 0 < length
  node : Fin length ↪o Fin (n+1)

namespace CutPath

variable (P : CutPath n)

def menu : Finset (Fin (n+1)) := Finset.univ.image P.node

def first : Fin (n+1) := P.node ⟨0,P.pos⟩

def last : Fin (n+1) := P.node ⟨P.length-1,by have := P.pos; omega⟩

lemma mem_menu (p : Fin (n+1)) : p ∈ P.menu ↔ ∃ i, P.node i = p := by
  simp [menu]

lemma node_mem (i : Fin P.length) : P.node i ∈ P.menu :=
  (P.mem_menu _).mpr ⟨i,rfl⟩

lemma nonempty : P.menu.Nonempty := ⟨P.first,P.node_mem _⟩

lemma card : P.menu.card = P.length := by
  rw [menu,Finset.card_image_of_injective _ P.node.injective,Finset.card_univ,Fintype.card_fin]

/-- Sort the counts of a nonempty menu into the path order. -/
def ofMenu (T : Finset (Fin (n+1))) (hne : T.Nonempty) : CutPath n :=
  ⟨T.card,Finset.card_pos.mpr hne,T.orderEmbOfFin rfl⟩

lemma ofMenu_menu (T : Finset (Fin (n+1))) (hne : T.Nonempty) : (ofMenu T hne).menu = T := by
  ext p
  rw [mem_menu]
  change p ∈ Set.range (T.orderEmbOfFin rfl) ↔ p ∈ T
  rw [Finset.range_orderEmbOfFin]
  rfl

lemma first_least : IsLeast (P.menu : Set (Fin (n+1))) P.first := by
  refine ⟨P.node_mem _,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (P.mem_menu _).mp hp
  exact P.node.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))

lemma last_greatest : IsGreatest (P.menu : Set (Fin (n+1))) P.last := by
  refine ⟨P.node_mem _,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (P.mem_menu _).mp hp
  apply P.node.monotone
  simp only [Fin.le_def]
  omega

/-- Consecutive path indices are precisely adjacent counts in the selected menu. -/
lemma adjacent_iff (p q : Fin (n+1)) :
    Adjacent P.menu p q ↔
      ∃ i j : Fin P.length, i.val + 1 = j.val ∧ P.node i = p ∧ P.node j = q := by
  constructor
  · rintro ⟨hp,hq,hlt,h⟩
    obtain ⟨i,rfl⟩ := (P.mem_menu _).mp hp
    obtain ⟨j,rfl⟩ := (P.mem_menu _).mp hq
    have hij : i < j := P.node.lt_iff_lt.mp hlt
    let k : Fin P.length := ⟨i.val+1,by omega⟩
    have hk := h _ (P.node_mem k)
    rw [P.node.le_iff_le,P.node.le_iff_le] at hk
    simp only [Fin.le_def,k] at hk
    exact ⟨i,j,by omega,rfl,rfl⟩
  · rintro ⟨i,j,h,rfl,rfl⟩
    refine ⟨P.node_mem _,P.node_mem _,P.node.strictMono (by omega),?_⟩
    intro x hx
    obtain ⟨k,rfl⟩ := (P.mem_menu _).mp hx
    rw [P.node.le_iff_le,P.node.le_iff_le]
    omega

/-- The two terminal costs and all steps between consecutive nodes. -/
def pathCosts (b t : ℝ) : Set ℝ :=
  {c | c = endValue b t (reflectCut P.first) ∨ c = endValue b t P.last ∨
    ∃ i j : Fin P.length, i.val+1 = j.val ∧ c = gapValue b t (P.node i) (P.node j)}

theorem pathCosts_eq (b t : ℝ) : P.pathCosts b t = endpointAndGapCosts b t P.menu := by
  ext c
  constructor
  · rintro (h|h|⟨i,j,h,hc⟩)
    · exact .inr (.inl ⟨_,P.first_least,h⟩)
    · exact .inl ⟨_,P.last_greatest,h⟩
    · exact .inr (.inr ⟨_,_,(P.adjacent_iff _ _).mpr ⟨i,j,h,rfl,rfl⟩,hc⟩)
  · rintro (⟨p,hp,h⟩|⟨q,hq,h⟩|⟨p,q,ha,h⟩)
    · rw [hp.unique P.last_greatest] at h
      exact .inr (.inl h)
    · rw [hq.unique P.first_least] at h
      exact .inl h
    · obtain ⟨i,j,hij,rfl,rfl⟩ := (P.adjacent_iff _ _).mp ha
      exact .inr (.inr ⟨i,j,hij,h⟩)

theorem path_maximum (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) :
    IsGreatest (P.pathCosts b t) (menuValue b t P.menu) := by
  rw [P.pathCosts_eq]
  exact menuValue_bottleneck ht hb hn P.nonempty

end CutPath

/-- All attained maximum costs of paths visiting at most j counts. -/
def pathBottlenecks (n j : ℕ) (b t : ℝ) : Set ℝ :=
  {c | ∃ P : CutPath n, P.length ≤ j ∧ IsGreatest (P.pathCosts b t) c}

/-- The path and finite-menu formulations have the same set of numerical costs. -/
theorem pathBottlenecks_eq_menuCosts (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (j : ℕ) :
    pathBottlenecks n j b t = menuCosts n j b t := by
  ext c
  constructor
  · rintro ⟨P,h,he⟩
    exact ⟨P.menu,P.nonempty,P.card.trans_le h,(P.path_maximum ht hb hn).unique he⟩
  · rintro ⟨U,hU,hc,rfl⟩
    refine ⟨CutPath.ofMenu U hU,hc,?_⟩
    simpa only [CutPath.ofMenu_menu] using (CutPath.ofMenu U hU).path_maximum ht hb hn

theorem pathBottlenecks_finite (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n) (j : ℕ) :
    (pathBottlenecks n j b t).Finite := by
  rw [pathBottlenecks_eq_menuCosts ht hb hn]
  exact menuCosts_finite _ _ _ _

/-- An attained path minimum, equal to both native values and both presentation minima. -/
theorem cubic_path_minimum {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) {j : ℕ} (hj : 1 ≤ j) :
    let c := sInf (pathBottlenecks n j (2*a^3) t)
    IsLeast (pathBottlenecks n j (2*a^3) t) c ∧
      W_R (cubic ht a) K j = c ∧ W_M (cubic ht a) K j = c ∧
      IsLeast (allPresentationValues a K j extendedR) (ENNReal.ofReal c) ∧
      IsLeast (allPresentationValues a K j extendedM) (ENNReal.ofReal c) := by
  rw [pathBottlenecks_eq_menuCosts ht (by positivity) hn]
  obtain ⟨hc,hr,hm,_⟩ := cubic_finite_optimization ht ha hn hK hSK hKB hj
  exact ⟨hc,hr,hm,all_presentations ht ha hn hK hSK hKB hj⟩

end StructureCompetition.CubicMenus
