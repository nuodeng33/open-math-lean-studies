import ParityHistRecall
/-! B.5: reformulate the two obstruction tests for finite guarded arcs.
No uniform infinite-word conclusion is an input here. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {n k N J : ℕ} {E r : ℝ}

variable {τ : Type} [Fintype τ] {D : Dynamics ι} {P : Guard ι} {s : ℝ}
  {u : Row} {w : Fin n → ι} {cut : τ → Row → Prop}

def Arc (D : Dynamics ι) (P : Guard ι) (s : ℝ)
    (w : Fin n → ι) (z : ListOf n) :=
  Trail D P (slab D) w z ∧ ∀ i, (z i).1 = 0 ∧ (z i).2.1 = s

def Loop (D : Dynamics ι) (P : Guard ι) (s : ℝ) (N : ℕ) (u : Row) (a : ι) : Prop :=
  ∃ (n : ℕ) (h : 0<n) (w : Fin n → ι) (z : ListOf n), n ≤ N ∧ Arc D P s w z ∧
    z 0=u ∧ z (Fin.last n)=u ∧ w ⟨0,h⟩=a

def LoopClaim (D : Dynamics ι) (P : Guard ι) (s : ℝ) (N : ℕ) :=
  ∀ u a a', Loop D P s N u a → Loop D P s N u a' → a=a'

def CutClaim (D : Dynamics ι) (P : Guard ι) (s : ℝ) (cut : τ → Row → Prop) (k : ℕ) :=
  ∀ n : ℕ, 0<n → n<k → ∀ (w : Fin n → ι) (l : τ) (z z' : ListOf n),
    Arc D P s w z → Arc D P s w z' →
    cut l (z 0) → cut l (z (Fin.last n)) → cut l (z' 0) → cut l (z' (Fin.last n)) →
    z 0=z' 0

theorem arc_sub {z : ListOf n} (h : Arc D P s w z) {i j : Fin n} (hij : i<j) :
    ∃ (m : ℕ) (hm : 0<m) (w' : Fin m → ι) (z' : ListOf m),
      m=j.val-i.val ∧ Arc D P s w' z' ∧ z' 0=z i.castSucc ∧
        z' (Fin.last m)=z j.castSucc ∧ w' ⟨0,hm⟩=w i := by
  let m := j.val-i.val
  have hm : 0<m := Nat.sub_pos_of_lt hij
  let idx := fun a : Fin m => (⟨i.val+a.val,by unfold m at *;omega⟩ : Fin n)
  let pos := fun a : Fin (m+1) => (⟨i.val+a.val,by unfold m at *;omega⟩ : Fin (n+1))
  refine ⟨m,hm,w ∘ idx,z ∘ pos,rfl,⟨⟨fun a => h.1.1 (pos a),fun a => h.1.2 (idx a)⟩,
    fun a => h.2 (pos a)⟩,?_,?_,?_⟩
  · rfl
  · apply congrArg z
    apply Fin.ext
    change i.val + m = j.val
    exact Nat.add_sub_of_le hij.le
  · rfl

def cutKeys (ι τ : Type) (k : ℕ) := (Σ n : Fin k, Fin n.val → ι) × τ
noncomputable instance keysFinite (ι τ : Type) [Fintype ι] [Fintype τ] (k : ℕ) :
    Fintype (cutKeys ι τ k) := by unfold cutKeys; infer_instance

theorem exceptional (h : CutClaim D P s cut k) :
    ∃ T : Finset Row, T.card ≤ Fintype.card (cutKeys ι τ k) ∧
    ∀ (n : ℕ), 0<n → n<k → ∀ (w : Fin n → ι) (l : τ) (z : ListOf n),
      Arc D P s w z → cut l (z 0) → cut l (z (Fin.last n)) → z 0 ∈ T := by
  have hsel (m : Fin k) (v : Fin m.val → ι) (l : τ) :
      ∃ t : Row, 0<m.val → ∀ z : ListOf m.val, Arc D P s v z →
        cut l (z 0) → cut l (z (Fin.last m.val)) → z 0=t := by
    by_cases ha : ∃ z : ListOf m.val, Arc D P s v z ∧
        cut l (z 0) ∧ cut l (z (Fin.last m.val))
    · obtain ⟨z,hz,h₀,h₁⟩ := ha
      exact ⟨z 0,fun hp z' hz' h₀' h₁' => h _ hp m.isLt v l z' z hz' hz h₀' h₁' h₀ h₁⟩
    · exact ⟨0,fun _ z hz h₀ h₁ => False.elim (ha ⟨z,hz,h₀,h₁⟩)⟩
  choose pick hpick using hsel
  let f : cutKeys ι τ k → Row := fun a => pick a.1.1 a.1.2 a.2
  refine ⟨univ.image f,card_image_le.trans (le_of_eq card_univ),?_⟩
  intro n hn hn' v l z hz h₀ h₁
  exact mem_image.mpr ⟨⟨⟨⟨n,hn'⟩,v⟩,l⟩,mem_univ _,(hpick ⟨n,hn'⟩ v l hn z hz h₀ h₁).symm⟩

#print axioms arc_sub
#print axioms exceptional

end MAIS.CoinLine.Parity.History
