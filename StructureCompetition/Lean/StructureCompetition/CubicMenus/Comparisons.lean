module

public import StructureCompetition.CubicMenus.PairMin
public import StructureCompetition.CubicMenus.Shortest

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n p q u v : ℕ} {b t w : ℝ}

/-- Exactly the comparisons used by the three integer searches.
At most four evaluations of a single mass enter one comparison. -/
structure MassOracle where
  step : ℕ → ℕ → Bool
  bindStep : ℕ → ℕ → ℕ → ℕ → Bool
  single : ℕ → ℕ → Bool
  pair : ℕ → ℕ → ℕ → ℕ → Bool

structure OracleCorrect (O : MassOracle) (b t w : ℝ) : Prop where
  step : ∀ p i, 1 ≤ i → (O.step p i = true ↔
    signCost b t w p i ≤ signCost b t w p (i+1))
  bindStep : ∀ p q g i, 1 ≤ i → i+1 < g → (O.bindStep p q g i = true ↔
    signCost b t w p i + signCost b t w q (g-i) ≤
    signCost b t w p (i+1) + signCost b t w q (g-(i+1)))
  single : ∀ p i, 1 ≤ i → (O.single p i = true ↔ 1 ≤ signCost b t w p i)
  pair : ∀ p q i j, 1 ≤ i → 1 ≤ j → (O.pair p q i j = true ↔
    1 ≤ signCost b t w p i + signCost b t w q j)

noncomputable def realOracle (b t w : ℝ) : MassOracle where
  step p i := decide (signCost b t w p i ≤ signCost b t w p (i+1))
  bindStep p q g i := decide (signCost b t w p i + signCost b t w q (g-i) ≤
    signCost b t w p (i+1) + signCost b t w q (g-(i+1)))
  single p i := decide (1 ≤ signCost b t w p i)
  pair p q i j := decide (1 ≤ signCost b t w p i + signCost b t w q j)

theorem realOracle_correct (b t w : ℝ) : OracleCorrect (realOracle b t w) b t w := by
  constructor <;> intros <;> simp [realOracle]

/-- Return the admissibility bit and count scalar comparisons. -/
def checkEnd (O : MassOracle) (n p : ℕ) : Bool × ℕ :=
  if n ≤ p then (true,0)
  else
    let r := firstMinBy (O.step p) 1 (n-p)
    (O.single p r.1,r.2+1)

def searchPair (O : MassOracle) (p q g : ℕ) : (ℕ × ℕ) × ℕ :=
  let r := firstMinBy (O.step p) 1 (g-1)
  let s := firstMinBy (O.step q) 1 (g-1)
  if r.1+s.1 ≤ g then ((r.1,s.1),r.2+s.2)
  else
    let z := firstMinBy (O.bindStep p q g) (g-s.1) r.1
    ((z.1,g-z.1),r.2+s.2+z.2)

def checkEdge (O : MassOracle) (n p q : ℕ) : Bool × ℕ :=
  if q-p < 2 then (true,0)
  else
    let uv := searchPair O p (n-q) (q-p)
    (O.pair p (n-q) uv.1.1 uv.1.2,uv.2+1)

variable {O : MassOracle}

lemma sign_search (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (p : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    let r := firstMinBy (O.step p) 1 h
    FirstMinimum (signCost b t w p) 1 h r.1 ∧ r.2 ≤ Nat.clog 2 h := by
  have he := firstMinBy_correct (cmp := O.step p) hh (signCost_falling ht hb hw p h)
    (fun i hi _ => ho.step p i hi)
  rwa [Nat.sub_add_cancel hh] at he

theorem checkEnd_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (n p : ℕ) :
    ((checkEnd O n p).1 = true ↔ ¬EndViolation n b t w p) ∧
    (checkEnd O n p).2 ≤ Nat.clog 2 (n+1)+1 := by
  unfold checkEnd
  split
  next h =>
    refine ⟨iff_of_true rfl ?_,Nat.zero_le _⟩
    rintro ⟨i,hi,hs,_⟩
    omega
  next h =>
    let r := firstMinBy (O.step p) 1 (n-p)
    obtain ⟨hm,hc⟩ := sign_search ho hb ht hw p (h := n-p) (by omega)
    refine ⟨?_,Nat.succ_le_succ (hc.trans (Nat.clog_mono_right _ (by omega)))⟩
    change O.single p r.1 = true ↔ _
    rw [ho.single p r.1 hm.left]
    constructor
    · rintro hmin ⟨u,hu,hs,hc⟩
      exact hc.not_ge (hmin.trans (hm.le hu hs))
    · intro hv
      exact le_of_not_gt fun hlt => hv ⟨r.1,hm.left,hm.right,hlt⟩

theorem searchPair_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (p q : ℕ) {g : ℕ} (hg : 2 ≤ g) :
    let uv := searchPair O p q g
    BestPair (signCost b t w p) (signCost b t w q) g uv.1 ∧
    uv.2 ≤ 3 * Nat.clog 2 g := by
  let a := firstMinBy (O.step p) 1 (g-1)
  let d := firstMinBy (O.step q) 1 (g-1)
  have ha : FirstMinimum (signCost b t w p) 1 (g-1) a.1 :=
    (sign_search ho hb ht hw p (by omega)).1
  have hd : FirstMinimum (signCost b t w q) 1 (g-1) d.1 :=
    (sign_search ho hb ht hw q (by omega)).1
  have ha' := ha.right
  have hd' := hd.right
  have hm : Nat.clog 2 (g-1) ≤ Nat.clog 2 g := Nat.clog_mono_right _ (by omega)
  have hca : a.2 ≤ Nat.clog 2 g :=
    (sign_search ho hb ht hw p (h := g-1) (by omega)).2.trans hm
  have hcd : d.2 ≤ Nat.clog 2 g :=
    (sign_search ho hb ht hw q (h := g-1) (by omega)).2.trans hm
  unfold searchPair
  dsimp only
  split
  next h =>
    refine ⟨⟨ha.left,hd.left,h,fun i j hi hj hs =>
      add_le_add (ha.le hi (by omega)) (hd.le hj (by omega))⟩,?_⟩
    change a.2+d.2 ≤ _
    omega
  next h =>
    change ¬a.1+d.1 ≤ g at h
    let z := firstMinBy (O.bindStep p q g) (g-d.1) a.1
    have hc := binding_falling (signCost_falling ht hb hw p _) (signCost_falling ht hb hw q _) ha hd
    obtain ⟨hz,hcount⟩ := firstMinBy_correct (cmp := O.bindStep p q g) (by omega) hc
      (fun i hi hi' => ho.bindStep p q g i (by omega) (by omega))
    change FirstMinimum _ _ _ z.1 at hz
    have hl := hz.left
    have hr := hz.right
    have hcz : z.2 ≤ Nat.clog 2 g := hcount.trans (Nat.clog_mono_right _ (by omega))
    change BestPair _ _ g (z.1,g-z.1) ∧ a.2+d.2+z.2 ≤ _
    refine ⟨⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩,by omega⟩
    intro i j hi hj hs
    obtain ⟨r,hr₁,hr₂,hr₃⟩ := bind_optimal ha hd (by omega) hi hj hs
    exact (hz.le hr₁ hr₂).trans hr₃

theorem checkEdge_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) {n p q : ℕ} (hq : q ≤ n) :
    ((checkEdge O n p q).1 = true ↔ ¬GapViolation n b t w p q) ∧
    (checkEdge O n p q).2 ≤ 3 * Nat.clog 2 (n+1)+1 := by
  unfold checkEdge
  split
  next h => exact ⟨iff_of_true rfl (no_gap_one_step b t w (by omega)),Nat.zero_le _⟩
  next h =>
    let uv := searchPair O p (n-q) (q-p)
    obtain ⟨hm,hc⟩ := searchPair_correct ho hb ht hw p (n-q) (g := q-p) (by omega)
    refine ⟨?_,Nat.succ_le_succ (hc.trans (Nat.mul_le_mul_left _
      (Nat.clog_mono_right _ (by omega))))⟩
    change O.pair p (n-q) uv.1.1 uv.1.2 = true ↔ _
    rw [ho.pair _ _ _ _ hm.left hm.right]
    constructor
    · rintro hmin ⟨u,v,hu,hv,hs,hc⟩
      exact hc.not_ge (hmin.trans (hm.optimal u v hu hv hs))
    · intro hv
      exact le_of_not_gt fun hlt => hv ⟨_,_,hm.left,hm.right,hm.total,hlt⟩

end StructureCompetition.CubicMenus
