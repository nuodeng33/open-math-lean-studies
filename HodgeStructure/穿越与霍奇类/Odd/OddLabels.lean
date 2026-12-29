import OddLists

noncomputable section
namespace OddCube
variable {V W : Type}

abbrev Mark (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def swap (a : Mark n) : Mark n := (a.1,!a.2)

def Fit (l : List (Mark n)) :=
  ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2

def First (l : List (Mark n)) (x : Mark n) :=
  x ∈ l ∧ ∀ y ∈ l, x.1 ≤ y.1

def selects (l : List (Mark n)) := ∃ x, First l x ∧ x.2 = true

def pick (l : List (Mark n)) : Bool := by
  classical
  exact decide (selects l)

theorem first_mem {l : List (Mark n)} (h : l ≠ []) : ∃ x, First l x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨y, by simp [First]⟩
    obtain ⟨x,hx,hmin⟩ := ih e
    rcases le_total x.1 y.1 with g|g
    · exact ⟨x,List.mem_cons_of_mem _ hx,
        fun z hz => (List.mem_cons.mp hz).elim (fun he => he.symm ▸ g) (hmin _)⟩
    exact ⟨y,by simp,fun z hz => (List.mem_cons.mp hz).elim
      (fun he => by rw [he]) (fun h' => g.trans (hmin z h'))⟩

theorem pick_first {l : List (Mark n)} {a : Mark n} (hf : Fit l)
    (ha : First l a) : pick l = a.2 := by
  classical
  have h : selects l ↔ a.2 = true := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact (hf a ha.1 x hx.1 (le_antisymm (ha.2 _ hx.1) (hx.2 _ ha.1))).trans he
    · exact fun he => ⟨a,ha,he⟩
  simp [pick,h]

theorem swap_fit {l : List (Mark n)} (h : Fit l) : Fit (l.map swap) := by
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact congrArg Bool.not (h a ha b hb he)

theorem opposite_pick {l : List (Mark n)} (hf : Fit l) (he : l ≠ []) :
    pick (l.map swap) = !pick l := by
  obtain ⟨x,hx⟩ := first_mem he
  have f : First (l.map swap) (swap x) := by
    refine ⟨List.mem_map.mpr ⟨x,hx.1,rfl⟩,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact hx.2 z hz
  rw [pick_first (swap_fit hf) f, pick_first hf hx]
  rfl

theorem pick_sym : SymmetricCo (pick (n:=n)) := by
  classical
  intro l r h
  have e (x : Mark n) : x ∈ l ↔ x ∈ r := h.mem_iff
  have t : selects l ↔ selects r := by simp only [selects,First,e]
  simp only [pick,t]

theorem fit_length {l : List (Mark n)} (hf : Fit l) (hn : l.Nodup) :
    l.length ≤ n := by
  have h : (l.map Prod.fst).Nodup := hn.map_on fun a ha b hb e =>
    Prod.ext e (hf a ha b hb e)
  simpa using h.length_le_card

theorem fit_mono {l r : List (Mark n)} (hl : Fit l) (hs : ∀ x ∈ r, x ∈ l) :
    Fit r := fun x hx y hy => hl x (hs _ hx) y (hs _ hy)

end OddCube
