import CubePair

namespace SpinCube

/-- Two 9-cube projections. Their output sizes count independent directions. -/
def Expansion (p q w : ℕ) : Prop :=
  ∃ a b c d : Subset 9, size 9 a=p ∧ size 9 c=q ∧
    covers 9 a b ∧ covers 9 c d ∧ size 9 b + size 9 d ≤ w

theorem expansion {p q w : ℕ}
    (h : Expansion p q w) (hp : 129 ≤ p) (hq : 129 ≤ q) (hs : 387 ≤ p+q) :
    638 ≤ w := by
  obtain ⟨a,b,c,d,rfl,rfl,hu,hv,hw⟩ := h
  exact le_trans (two hu hv hp hq hs) hw

/-- Single-column labels are distributed in groups indexed by a list.
Double labels are available once in each group. -/
def Colored (m w : ℕ) : Prop :=
  ∃ p : ℕ, ∃ xs : List ℕ, m=2*p+xs.sum ∧
    (∀ c ∈ xs, 2*(p+c) ≤ m) ∧
    (∀ ys : List ℕ, ys.Sublist xs → Expansion (p+ys.sum) (m-(p+ys.sum)) w)

theorem colored {m w : ℕ} (h : Colored m w) (hm : 387 ≤ m) : 638 ≤ w := by
  obtain ⟨p,xs,rfl,hs,hx⟩ := h
  obtain ⟨ys,hy,ha,hb⟩ := grouping hm hs
  exact expansion (hx ys hy) ha (by omega) (by omega)

/-- At a tie both columns have a pure intersection no larger than half.
The last term counts forced pure outputs and the opposite projection. -/
def Mixed (m w : ℕ) : Prop :=
  ∃ k l t : ℕ, k+l+t=m ∧ 2*k ≤ m ∧ 2*l ≤ m ∧
    Expansion k (l+t) w ∧ Expansion l (k+t) w ∧
    ∃ a b : Subset 9, size 9 a=l+t ∧ covers 9 a b ∧ k+t+size 9 b ≤ w

theorem mixed {m w : ℕ} (h : Mixed m w) (hm : 387 ≤ m) : 638 ≤ w := by
  obtain ⟨k,l,t,ht,hk,hl,hx,hy,a,b,ha,hb,hw⟩ := h
  by_cases hp : 129 ≤ k
  · exact expansion hx hp (by omega) (by omega)
  by_cases hq : 129 ≤ l
  · exact expansion hy hq (by omega) (by omega)
  have hd := large hb (by omega)
  omega

theorem cube_bound {m w : ℕ} (h : Colored m w ∨ Mixed m w)
    (hm : 387 ≤ m) : 638 ≤ w :=
  h.elim (fun c => colored c hm) (fun c => mixed c hm)

theorem budget {m w e f d : ℕ} (h : Colored m w ∨ Mixed m w)
    (hm : m+e=512) (hw : w ≤ 512+f) (he : e ≤ d) (hf : f ≤ d) :
    126 ≤ d := by
  by_contra! hd
  have hex := cube_bound h (by omega)
  omega

end SpinCube
