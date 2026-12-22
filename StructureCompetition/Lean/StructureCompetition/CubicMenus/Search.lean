module

public import StructureCompetition.CubicMenus.Comparisons

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {O : MassOracle} {n p q k l h d : ℕ} {b t w : ℝ}

/-- A bisecting comparison that itself has a certified cost. -/
def chargedBisect (test : ℕ → Bool × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | fuel+1, lo, hi =>
      if lo < hi then
        let m := (lo+hi+1)/2
        let bit := test m
        let r := if bit.1 then chargedBisect test fuel m hi
                 else chargedBisect test fuel lo (m-1)
        (r.1,r.2+bit.2)
      else (lo,0)

theorem charged_correct (test : ℕ → Bool × ℕ) (hl : l ≤ h)
    (hk : ∀ i, l ≤ i → i ≤ h → (test i).2 ≤ k) (d : ℕ) :
    (chargedBisect test d l h).1 = (bisect (fun i => (test i).1) d l h).1 ∧
    (chargedBisect test d l h).2 ≤ d*k := by
  induction d generalizing l h with
  | zero => simp [chargedBisect,bisect]
  | succ d ih =>
    rw [chargedBisect,bisect,Nat.succ_mul]
    split
    next hlt =>
      dsimp only
      let m := (l+h+1)/2
      have hm : l < m ∧ m ≤ h := by unfold m; omega
      have hc := hk m hm.1.le hm.2
      split
      · obtain ⟨he,hbound⟩ := ih hm.2 (fun i hmi => hk _ (hm.1.le.trans hmi))
        exact ⟨he,Nat.add_le_add hbound hc⟩
      · obtain ⟨he,hbound⟩ := ih (l := l) (h := m-1) (by omega)
          (fun i hi hi' => hk i hi (by omega))
        exact ⟨he,Nat.add_le_add hbound hc⟩
    next => exact ⟨rfl,Nat.zero_le _⟩

def chargedLast (test : ℕ → Bool × ℕ) (l h : ℕ) : ℕ × ℕ :=
  chargedBisect test (Nat.clog 2 (h-l+1)) l h

theorem chargedLast_correct (test : ℕ → Bool × ℕ) (hl : l ≤ h)
    (hfirst : (test l).1 = true)
    (hanti : ∀ i j, l ≤ i → i ≤ j → j ≤ h → (test j).1 = true → (test i).1 = true)
    (hk : ∀ i, l ≤ i → i ≤ h → (test i).2 ≤ k) :
    let r := chargedLast test l h
    l ≤ r.1 ∧ r.1 ≤ h ∧ (test r.1).1 = true ∧
      (∀ i, l ≤ i → i ≤ h → (test i).1 = true → i ≤ r.1) ∧
      r.2 ≤ Nat.clog 2 (h-l+1) * k := by
  have he := charged_correct test hl hk (Nat.clog 2 (h-l+1))
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := lastTrue_correct (test := fun i => (test i).1) hl hfirst hanti
  dsimp only [chargedLast]
  rw [he.1]
  exact ⟨h₁,h₂,h₃,h₄,he.2⟩

def searchBound (n : ℕ) : ℕ := Nat.clog 2 (n+1) * (3 * Nat.clog 2 (n+1) + 1)

def startBy (O : MassOracle) (n : ℕ) : ℕ × ℕ :=
  chargedLast (fun q => checkEnd O n (n-q)) 0 n

def jumpBy (O : MassOracle) (n p : ℕ) : ℕ × ℕ :=
  chargedLast (checkEdge O n p) (p+1) n

theorem startBy_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (n : ℕ) :
    (startBy O n).1 = (startCut n b t w).val ∧ (startBy O n).2 ≤ searchBound n := by
  let f := fun q => checkEnd O n (n-q)
  have h (i) : (f i).1 = true ↔ ¬EndViolation n b t w (n-i) :=
    (checkEnd_correct ho hb ht hw _ _).1
  have hanti (i j : ℕ) (_ : 0 ≤ i) (hij : i ≤ j) (_ : j ≤ n) (hj : (f j).1 = true) :
      (f i).1 = true := (h i).mpr fun hv => (h j).mp hj
        (endViolation_mono hb.le hw (Nat.sub_le_sub_left hij n) hv)
  obtain ⟨_,hr,htest,hm,hc⟩ := chargedLast_correct f (Nat.zero_le n)
    ((h 0).mpr (end_at_n _ _ _ _)) hanti
    (k := 3*Nat.clog 2 (n+1)+1) (fun i _ _ => (checkEnd_correct ho hb ht hw n (n-i)).2.trans
      (by omega))
  have hle := le_startCut (p := ⟨_,Nat.lt_succ_of_le hr⟩) ((h _).mp htest)
  refine ⟨le_antisymm (Fin.mk_le_mk.mp hle) ?_,hc⟩
  exact hm _ (Nat.zero_le _) (Nat.le_of_lt_succ (startCut n b t w).isLt)
    ((h _).mpr (startCut_ok _ _ _ _))

theorem jumpBy_correct (ho : OracleCorrect O b t w) (hb : 0 < b) (ht : 1 ≤ t)
    (hw : 0 < w) (p : Fin (n+1)) (hp : p.val < n) :
    (jumpBy O n p.val).1 = (jump b t w p).val ∧ (jumpBy O n p.val).2 ≤ searchBound n := by
  have h (i : ℕ) (hi : i ≤ n) : (checkEdge O n p.val i).1 = true ↔
      ¬GapViolation n b t w p.val i := (checkEdge_correct ho hb ht hw hi).1
  have hanti (i j : ℕ) (_ : p.val+1 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
      (hv : (checkEdge O n p.val j).1 = true) : (checkEdge O n p.val i).1 = true :=
    (h i (hij.trans hj)).mpr fun ha =>
      (h j hj).mp hv (gapViolation_mono hb.le hw le_rfl hij ha)
  obtain ⟨_,hr,htest,hm,hc⟩ := chargedLast_correct (checkEdge O n p.val) hp
    ((h _ hp).mpr (no_gap_one_step _ _ _ le_rfl)) hanti
    (k := 3*Nat.clog 2 (n+1)+1)
    (fun i _ hi => (checkEdge_correct (p := p.val) ho hb ht hw hi).2)
  have hle := le_jump (q := ⟨_,Nat.lt_succ_of_le hr⟩) (p := p) ((h _ hr).mp htest)
  refine ⟨le_antisymm (Fin.mk_le_mk.mp hle) ?_,hc.trans
    (Nat.mul_le_mul_right _ (Nat.clog_mono_right _ (by omega : n-(p.val+1)+1 ≤ n+1)))⟩
  have hbound := Nat.le_of_lt_succ (jump b t w p).isLt
  exact hm _ (Fin.mk_lt_mk.mp (jump_progress b t w hp)) hbound
    ((h _ hbound).mpr (jump_ok b t w p))

end StructureCompetition.CubicMenus
