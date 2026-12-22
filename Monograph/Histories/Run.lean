module

public import MatrixCertificates.MultiplicationClassifyResult

/-! Real programs with the degrees of both operands retained at each step. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


abbrev Tag := ℕ × ℕ
abbrev History := List Tag
abbrev Poly := ℝ[X]
abbrev State := Space ℝ
abbrev Vec := Fin 33 → ℝ

def extend (V : State) (f : Poly) : State := V ⊔ Submodule.span ℝ {f}

def Bound (V : State) (d : ℕ) : Prop := ∀ f ∈ V, natDegree f ≤ d

/-- The initial, intermediate and final spaces are the actual spaces.
Only the order within a product is normalized. -/
inductive Walk : State → History → State → Prop
  | nil (V : State) : Walk V [] V
  | cons {V W : State} {h : History} {f g : Poly} (hf : f ∈ V) (hg : g ∈ V)
      (ord : f.natDegree ≤ g.natDegree) (tail : Walk (extend V (f*g)) h W) :
      Walk V ((f.natDegree,g.natDegree)::h) W

def Reaches (V : State) (h : History) (p : Poly) : Prop :=
  ∃ W, Walk V h W ∧ p ∈ W

def Tagged (h : History) (p : Poly) : Prop :=
  Reaches (inputs ℝ) h p ∧ p.natDegree = 32

def vector (p : Poly) : Vec := fun i => p.coeff i

def image (h : History) : Set Vec := {v | ∃ p, Tagged h p ∧ vector p = v}

variable {V W U : State} {h k : History} {f g p : Poly} {a b d n : ℕ}

theorem walk_cons_iff :
    Walk V ((a,b)::h) W ↔ ∃ f ∈ V, ∃ g ∈ V,
      natDegree f = a ∧ natDegree g = b ∧ a ≤ b ∧ Walk (extend V (f*g)) h W := by
  constructor
  · intro hw
    cases hw with
    | cons hf hg ho rest => exact ⟨_,hf,_,hg,rfl,rfl,ho,rest⟩
  · rintro ⟨f,hf,g,hg,rfl,rfl,ho,rest⟩
    exact .cons hf hg ho rest

theorem walk_nil_iff : Walk V [] W ↔ V = W := by
  constructor
  · intro pr
    cases pr
    rfl
  · rintro rfl
    exact .nil _

theorem Walk.append (left : Walk V h U) (right : Walk U k W) : Walk V (h ++ k) W := by
  induction left with
  | nil => exact right
  | cons hf hg ho _ ih => exact .cons hf hg ho (ih right)

theorem walk_append_iff : Walk V (h ++ k) W ↔ ∃ U, Walk V h U ∧ Walk U k W := by
  induction h generalizing V with
  | nil => simp [walk_nil_iff]
  | cons pair h ih =>
    rcases pair with ⟨a,b⟩
    constructor
    · intro run
      obtain ⟨f,hf,g,hg,h₁,h₂,ho,rest⟩ := walk_cons_iff.mp run
      obtain ⟨U,left,right⟩ := ih.mp rest
      exact ⟨U,walk_cons_iff.mpr ⟨f,hf,g,hg,h₁,h₂,ho,left⟩,right⟩
    · rintro ⟨_,left,right⟩
      exact left.append right

theorem Walk.le (run : Walk V h W) : V ≤ W := by
  induction run with
  | nil => exact le_rfl
  | cons _ _ _ _ ih => exact le_trans le_sup_left ih

theorem Walk.mono (run : Walk V h W) (inc : V ≤ U) :
    ∃ Z, Walk U h Z ∧ W ≤ Z := by
  induction run generalizing U with
  | nil => exact ⟨U,.nil _,inc⟩
  | @cons V W h f g hf hg ho _ ih =>
    obtain ⟨Z,rest,le⟩ := ih (U:=extend U (f*g)) (sup_le_sup_right inc _)
    exact ⟨Z,.cons (inc hf) (inc hg) ho rest,le⟩

theorem Reaches.mono (pr : Reaches V h p) (inc : V ≤ U) : Reaches U h p := by
  obtain ⟨_,run,hp⟩ := pr
  obtain ⟨_,rest,le⟩ := run.mono inc
  exact ⟨_,rest,le hp⟩

theorem Reaches.computes (pr : Reaches V h p) : Computes V h.length p := by
  obtain ⟨_,run,hp⟩ := pr
  induction run with
  | nil => exact .finish hp
  | cons hf hg _ _ ih => exact .gate hf hg (ih hp)

theorem computes_iff : Computes V n p ↔ ∃ h : History, h.length = n ∧ Reaches V h p := by
  constructor
  · intro pr
    induction pr with
    | finish hp => exact ⟨[],rfl,_,.nil _,hp⟩
    | @gate V n p f g hf hg _ ih =>
      obtain ⟨h,hlen,W,rest,hp⟩ := ih
      rcases le_total (natDegree f) (natDegree g) with hor|hor
      · exact ⟨_,by rw [List.length_cons,hlen],W,.cons hf hg hor rest,hp⟩
      · have rest' : Walk (extend V (g*f)) h W := by rw [mul_comm]; exact rest
        exact ⟨_,by rw [List.length_cons,hlen],W,.cons hg hf hor rest',hp⟩
  · rintro ⟨h,rfl,pr⟩
    exact pr.computes

theorem output_iff (v : Vec) :
    v ∈ Upper.coefficientOutputs 32 ↔ ∃ h : History, h.length ≤ 6 ∧ v ∈ image h := by
  constructor
  · rintro ⟨p,n,hn,prog,deg,eq⟩
    obtain ⟨h,rfl,pr⟩ := computes_iff.mp prog
    exact ⟨h,hn,p,⟨pr,deg⟩,(funext eq).symm⟩
  · rintro ⟨h,hn,p,⟨pr,deg⟩,rfl⟩
    exact ⟨p,_,hn,pr.computes,deg,fun _ => rfl⟩

theorem Bound.mono (hv : Bound V d) (h : d ≤ a) : Bound V a :=
  fun f hf => (hv f hf).trans h

theorem Bound.extend_one (hv : Bound V d) (hf : f.natDegree ≤ d) :
    Bound (extend V f) d := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact (natDegree_add_le ..).trans (max_le (hv _ hx) ((natDegree_smul_le ..).trans hf))

theorem Bound.extend_mul (hv : Bound V d) (hf : f ∈ V) (hg : g ∈ V) :
    Bound (extend V (f*g)) (2*d) :=
  (hv.mono (by omega : d ≤ 2*d)).extend_one
    ((natDegree_mul_le ..).trans (by have := hv _ hf; have := hv _ hg; omega))

theorem Walk.bound (run : Walk V h W) (hv : Bound V d) : Bound W (2^h.length*d) := by
  exact fun _ hp => remaining_bound (Reaches.computes ⟨W,run,hp⟩) d hv

theorem small_factor (hv : Bound V d) (hl : d < f.natDegree) (hp : p ∈ extend V f)
    (low : p.natDegree < f.natDegree) : p ∈ V := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases hc : c=0
  · simpa [hc] using hx
  have he : (c • f).natDegree = f.natDegree := by rw [smul_eq_C_mul,natDegree_C_mul hc]
  have ht : x.natDegree < (c • f).natDegree := by rw [he]; exact (hv _ hx).trans_lt hl
  rw [natDegree_add_eq_right_of_natDegree_lt ht,he] at low
  exact (lt_irrefl _ low).elim

def doubles (d : ℕ) : ℕ → History
  | 0 => []
  | n+1 => (d,d) :: doubles (2*d) n

theorem doubles_length (d n : ℕ) : (doubles d n).length=n := by
  induction n generalizing d <;> simp [doubles, *]

/-- Attaining the doubling bound forces every operand degree. -/
theorem forced (pr : Reaches V h p) (hv : Bound V d)
    (high : 2^h.length*d ≤ p.natDegree) : h=doubles d h.length := by
  obtain ⟨W,run,hp⟩ := pr
  induction run generalizing d with
  | nil => rfl
  | @cons V W h f g hf hg ord rest ih =>
    have mf := hv _ hf
    have mg := hv _ hg
    have hb := hv.extend_mul hf hg
    simp only [List.length_cons,pow_succ,mul_assoc] at high
    have eq : f.natDegree=d ∧ g.natDegree=d := by
      by_contra hn
      have small : Bound (extend V (f*g)) (2*d-1) :=
        (hv.mono (by omega : d ≤ 2*d-1)).extend_one ((natDegree_mul_le ..).trans (by omega))
      have cmp := high.trans (rest.bound small _ hp)
      have lim := le_of_mul_le_mul_left cmp (by positivity : 0 < 2^h.length)
      omega
    have tail := ih hb high hp
    simp only [List.length_cons,doubles,eq.1,eq.2]
    exact congrArg (List.cons (d,d)) tail

end
end MultiplicationBudget.Histories
