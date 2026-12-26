module

public import RankCompetition.NR01.FluxWord

/-! Products of positive words, including the no-carry degree check. -/

@[expose] public section
set_option autoImplicit false
open RankCompetition.TR05.Radix
namespace RankCompetition.NR01.Flux.Packed

variable {B m i j : ℕ} {x y a b : ℝ} {u v : Word}

def mulW (u v : Word) : Word := ⟨u.bits*v.bits,u.size*v.size⟩

def Denotes (B m : ℕ) (x y : ℝ) (i : ℕ) (u : Word) (a : ℝ) : Prop :=
  ∃ l : List ℕ, l.length = u.size ∧ (l.map (B ^ ·)).sum = u.bits ∧
    (l.map (value m x y)).sum = a ∧ ∀ k ∈ l, k%m ≤ i

theorem Denotes.up (h : Denotes B m x y i u a) (hi : i ≤ j) :
    Denotes B m x y j u a := by
  obtain ⟨l,e,f,g,h⟩ := h
  exact ⟨l,e,f,g,fun k hk => (h _ hk).trans hi⟩

theorem Denotes.nil : Denotes B m x y i zero 0 :=
  ⟨[],rfl,rfl,rfl,by simp⟩

theorem Denotes.term (k : ℕ) (hk : k%m ≤ i) :
    Denotes B m x y i (atom B k) (value m x y k) :=
  ⟨[k],rfl,by simp [atom],by simp,by simpa⟩

theorem Denotes.add (ha : Denotes B m x y i u a) (hb : Denotes B m x y i v b) :
    Denotes B m x y i (plus u v) (a+b) := by
  obtain ⟨l,hl,el,ea,ha⟩ := ha
  obtain ⟨s,hs,es,eb,hb⟩ := hb
  exact ⟨l++s,by simp [hl,hs,plus],by simp [el,es,plus],by simp [ea,eb],
    fun k h => (List.mem_append.mp h).elim (ha k) (hb k)⟩

theorem Denotes.scale_nat (ha : Denotes B m x y i u a) (w : ℕ) :
    Denotes B m x y i (scale w u) (w*a) := by
  induction w with
  | zero => simpa [scale,zero] using (nil (x:=x) (y:=y) (i:=i) (B:=B) (m:=m))
  | succ w ih => simpa [scale,plus,Nat.succ_mul,add_mul] using ih.add ha

theorem Denotes.shift (h : Denotes B m x y j v b) {k : ℕ}
    (hk : k%m ≤ i) (hdeg : i+j < m) :
    Denotes B m x y (i+j) (mulW (atom B k) v) (value m x y k * b) := by
  obtain ⟨s,hs,es,rfl,h⟩ := h
  have hw : ((s.map (k+·)).map (value m x y)).sum =
      value m x y k * (s.map (value m x y)).sum := by
    clear hs es
    induction s with
    | nil => simp
    | cons l s ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
      rw [value_mul x y (by have := h l (by simp);omega)]
      rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
  refine ⟨s.map (k+·),by simp [hs,mulW,atom],?_,hw,?_⟩
  · simp only [mulW,atom,← es,List.map_map,Function.comp_def,pow_add]
    clear hs es hw h
    induction s with
    | nil => simp
    | cons l s ih => simp [mul_add,ih]
  · intro l hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    have he := h _ ht
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show k%m+t%m < m by omega)]
    omega

theorem Denotes.mul (ha : Denotes B m x y i u a) (hb : Denotes B m x y j v b)
    (hdeg : i+j < m) :
    Denotes B m x y (i+j) (mulW u v) (a*b) := by
  obtain ⟨l,hl,el,rfl,ha⟩ := ha
  have hu : u = ⟨(l.map (B ^ ·)).sum,l.length⟩ := by rw [hl,el]
  subst u
  clear hl el
  induction l with
  | nil =>
    simpa [mulW,zero] using (nil (x:=x) (y:=y) (i:=i+j) (B:=B) (m:=m))
  | cons k l ih =>
    have h₁ := hb.shift (ha k (by simp)) hdeg
    have h₂ := ih (fun t ht => ha t (List.mem_cons_of_mem _ ht))
    simpa [mulW,atom,plus,add_mul,add_comm v.size] using h₁.add h₂

end RankCompetition.NR01.Flux.Packed
