module

public import RankCompetition.NR01.FluxProduct

/-! Signed packed words and their arithmetic operations. -/

@[expose] public section
set_option autoImplicit false
open RankCompetition.TR05.Radix
namespace RankCompetition.NR01.Flux.Packed

structure Box where
  p : Word
  n : Word
  deg : ℕ

namespace Box

variable {B m : ℕ} {x y a b : ℝ} {u v : Box}

def nil : Box := ⟨zero,zero,0⟩
def X (B : ℕ) : Box := ⟨atom B 1,zero,1⟩
def Y (B m : ℕ) : Box := ⟨atom B m,zero,0⟩
def unit : Box := ⟨⟨1,1⟩,zero,0⟩
def flip (u : Box) : Box := ⟨u.n,u.p,u.deg⟩
def sum (u v : Box) : Box := ⟨plus u.p v.p,plus u.n v.n,max u.deg v.deg⟩
def mul (u v : Box) : Box :=
  ⟨plus (mulW u.p v.p) (mulW u.n v.n),plus (mulW u.p v.n) (mulW u.n v.p),u.deg+v.deg⟩
def scalar (a : ℕ) (u : Box) : Box := ⟨scale a u.p,scale a u.n,u.deg⟩
def power (u : Box) : ℕ → Box
  | 0 => unit
  | k+1 => (power u k).mul u

def ok (B m k : ℕ) (u : Box) : Bool :=
  decide (1 < B) && decide (1 < m) && decide (u.deg < m) &&
    decide (2*u.p.size < B) && decide (2*u.n.size < B) &&
    decide (u.n.bits ≤ u.p.bits) && small B k (u.p.bits-u.n.bits)

def Represents (B m : ℕ) (x y : ℝ) (u : Box) (a : ℝ) : Prop :=
  1 < m → u.deg < m →
    ∃ r s, Denotes B m x y u.deg u.p r ∧ Denotes B m x y u.deg u.n s ∧ a = r-s

namespace Represents

theorem const_zero : Represents B m x y nil 0 :=
  fun _ _ => ⟨0,0,Denotes.nil,Denotes.nil,by simp⟩

theorem const_one : Represents B m x y unit 1 := by
  intro hm _
  refine ⟨1,0,?_,Denotes.nil,by simp⟩
  simpa [value,atom,unit] using
    (Denotes.term (x:=x) (y:=y) (B:=B) (m:=m) (i:=0) 0 (by simp))

theorem var_X : Represents B m x y (X B) x := by
  intro hm _
  refine ⟨x,0,?_,Denotes.nil,by simp⟩
  simpa [value,Nat.div_eq_of_lt hm,Nat.mod_eq_of_lt hm,X] using
    (Denotes.term (x:=x) (y:=y) (B:=B) (m:=m) (i:=1) 1
      (by simp [Nat.mod_eq_of_lt hm]))

theorem var_Y : Represents B m x y (Y B m) y := by
  intro hm _
  refine ⟨y,0,?_,Denotes.nil,by simp⟩
  simpa [value,Nat.div_self (show 0 < m by omega),Y] using
    (Denotes.term (x:=x) (y:=y) (B:=B) (m:=m) (i:=0) m (by simp))

theorem neg (ha : Represents B m x y u a) : Represents B m x y u.flip (-a) := by
  intro hm hi
  obtain ⟨r,s,hr,hs,rfl⟩ := ha hm hi
  exact ⟨s,r,hs,hr,neg_sub ..⟩

theorem add (ha : Represents B m x y u a) (hb : Represents B m x y v b) :
    Represents B m x y (u.sum v) (a+b) := by
  intro hm hi
  change max u.deg v.deg < m at hi
  obtain ⟨r,s,hr,hs,rfl⟩ := ha hm (by omega)
  obtain ⟨t,w,ht,hw,rfl⟩ := hb hm (by omega)
  exact ⟨r+t,s+w,(hr.up (le_max_left ..)).add (ht.up (le_max_right ..)),
    (hs.up (le_max_left ..)).add (hw.up (le_max_right ..)),by ring⟩

theorem prod (ha : Represents B m x y u a) (hb : Represents B m x y v b) :
    Represents B m x y (u.mul v) (a*b) := by
  intro hm hi
  change u.deg + v.deg < m at hi
  obtain ⟨r,s,hr,hs,rfl⟩ := ha hm (by omega)
  obtain ⟨t,w,ht,hw,rfl⟩ := hb hm (by omega)
  exact ⟨r*t+s*w,r*w+s*t,(hr.mul ht hi).add (hs.mul hw hi),
    (hr.mul hw hi).add (hs.mul ht hi),by ring⟩

theorem times (ha : Represents B m x y u a) (c : ℕ) :
    Represents B m x y (scalar c u) (c*a) := by
  intro hm hi
  obtain ⟨r,s,hr,hs,rfl⟩ := ha hm hi
  exact ⟨c*r,c*s,hr.scale_nat c,hs.scale_nat c,mul_sub ..⟩

theorem pow (ha : Represents B m x y u a) (j : ℕ) :
    Represents B m x y (power u j) (a^j) := by
  induction j with
  | zero => rw [pow_zero];exact const_one
  | succ j ih => rw [pow_succ]; exact ih.prod ha

theorem nonneg (ha : Represents B m x y u a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (h : ok B m k u = true) : 0 ≤ a := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hB,hm⟩,hi⟩,hp⟩,hn⟩,he⟩,hs⟩ := h
  obtain ⟨r,s,⟨l,hl,el,rfl,_⟩,⟨t,ht,et,rfl,_⟩,rfl⟩ := ha hm hi
  exact sub_nonneg.mpr (Packed.compare hB k _ l t (hl.symm ▸ hp)
    (ht.symm ▸ hn) (by rw [el,et,Nat.add_sub_of_le he]) hs (value m x y)
    (fun _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)))

end Represents
end Box
end RankCompetition.NR01.Flux.Packed
