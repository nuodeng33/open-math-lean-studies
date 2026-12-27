import Mathlib.Tactic
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.BoxCheck
noncomputable section
abbrev B := ℤ × ℤ
def Holds (S:ℕ) (a:B) (x:ℝ):Prop := (a.1:ℝ)≤S*x ∧ S*x≤a.2
private theorem linbox {x l u k a b:ℝ} (hl:l≤x) (hu:x≤u)
 (ha:a≤l*k ∧ a≤u*k) (hb:l*k≤b ∧ u*k≤b):a≤x*k ∧ x*k≤b := by
 rcases le_total 0 k with h|h
 · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hl h),(mul_le_mul_of_nonneg_right hu h).trans hb.2⟩
 · exact ⟨ha.2.trans (mul_le_mul_of_nonpos_right hu h),(mul_le_mul_of_nonpos_right hl h).trans hb.1⟩
def InRange (L v H:ℤ):Prop:=L≤v ∧ v≤H
instance (l v h:ℤ):Decidable (InRange l v h):=inferInstanceAs (Decidable (_∧_))
def TimesOK (S:ℕ) (a b c:B):Prop :=
 let l:=c.1*(S:ℤ);let h:=c.2*(S:ℤ)
 InRange l (a.1*b.1) h ∧ InRange l (a.1*b.2) h ∧ InRange l (a.2*b.1) h ∧ InRange l (a.2*b.2) h
instance (s:ℕ) (a b c:B):Decidable (TimesOK s a b c):=inferInstanceAs (Decidable (_∧_∧_∧_))
theorem times_sound {S:ℕ} (hs:0<S) {a b c:B} {x y:ℝ} (hx:Holds S a x) (hy:Holds S b y) (chk:TimesOK S a b c):
 Holds S c (x*y) := by
 have pr:(0:ℝ)<(S:ℝ):=by exact_mod_cast hs
 obtain ⟨h00,h01,h10,h11⟩:=chk
 let L:ℝ:=c.1*(S:ℝ);let H:ℝ:=c.2*(S:ℝ)
 have corners {i j:ℤ} (h:InRange (c.1*(S:ℤ)) (i*j) (c.2*(S:ℤ))):L≤(i:ℝ)*j ∧ (i:ℝ)*j≤H := by
  unfold L H;constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2
 have h0:=corners h00;have h1:=corners h01;have h2:=corners h10;have h3:=corners h11
 have v0:=linbox hx.1 hx.2 ⟨h0.1,h2.1⟩ ⟨h0.2,h2.2⟩
 have v1:=linbox hx.1 hx.2 ⟨h1.1,h3.1⟩ ⟨h1.2,h3.2⟩
 have sh:=linbox hy.1 hy.2 (k:=S*x) ⟨by simpa [mul_comm] using v0.1,by simpa [mul_comm] using v1.1⟩
    ⟨by simpa [mul_comm] using v0.2,by simpa [mul_comm] using v1.2⟩
 have e:(S:ℝ)*y*((S:ℝ)*x)=((S:ℝ)*(x*y))*S:=by ring
 unfold L H at sh;rw [e] at sh
 exact ⟨(mul_le_mul_iff_left₀ pr).mp sh.1,(mul_le_mul_iff_left₀ pr).mp sh.2⟩

def PlusOK (a b c:B):Prop:=c.1≤a.1+b.1 ∧ a.2+b.2≤c.2
def NegOK (a c:B):Prop:=c.1 ≤ -a.2 ∧ -a.1≤c.2
def InvOK (S:ℕ) (a c:B):Prop:=
 (0<a.1 ∧ c.1*a.2≤(S:ℤ)^2 ∧ (S:ℤ)^2≤c.2*a.1) ∨
 (a.2<0 ∧ (S:ℤ)^2≤c.1*a.2 ∧ c.2*a.1≤(S:ℤ)^2)
def RatOK (S:ℕ) (n d:ℤ) (c:B):Prop:=0<d ∧ c.1*d≤n*S ∧ n*S≤c.2*d
instance (a b c:B):Decidable (PlusOK a b c):=inferInstanceAs (Decidable (_∧_))
instance (a c:B):Decidable (NegOK a c):=inferInstanceAs (Decidable (_∧_))
instance (s:ℕ) (a c:B):Decidable (InvOK s a c):=inferInstanceAs (Decidable ((_∧_∧_)∨(_∧_∧_)))
instance (s:ℕ) (n d:ℤ) (c:B):Decidable (RatOK s n d c):=inferInstanceAs (Decidable (_∧_∧_))
theorem plus_sound {S:ℕ} {a b c:B} {x y:ℝ} (hx:Holds S a x) (hy:Holds S b y) (hc:PlusOK a b c):Holds S c (x+y):=by
 obtain ⟨l,u⟩:=hc;unfold Holds at *;constructor
 · rw [mul_add];exact le_trans (by exact_mod_cast l) (add_le_add hx.1 hy.1)
 · rw [mul_add];exact le_trans (add_le_add hx.2 hy.2) (by exact_mod_cast u)
theorem neg_sound {S:ℕ} {a c:B} {x:ℝ} (hx:Holds S a x) (hc:NegOK a c):Holds S c (-x):=by
 obtain ⟨l,u⟩:=hc;unfold Holds at *;rw [mul_neg];exact ⟨le_trans (by exact_mod_cast l) (neg_le_neg hx.2),le_trans (neg_le_neg hx.1) (by exact_mod_cast u)⟩
theorem rat_sound {S:ℕ} {n d:ℤ} {c:B} (t:RatOK S n d c):Holds S c ((n:ℝ)/d):=by
 obtain ⟨hd,l,u⟩:=t;have dh:(0:ℝ)<d:=by exact_mod_cast hd
 unfold Holds;rw [←mul_div_assoc];constructor
 · apply (le_div_iff₀ dh).mpr;rw [mul_comm (S:ℝ)];exact_mod_cast l
 · apply (div_le_iff₀ dh).mpr;rw [mul_comm (S:ℝ)];exact_mod_cast u
theorem inv_sound {S:ℕ} (hs:0<S) {a c:B} {x:ℝ} (hx:Holds S a x) (chk:InvOK S a c) :
 Holds S c (x⁻¹) ∧ x≠0 := by
 let z:ℝ:=(S:ℝ)*x
 have h: (a.1:ℝ)≤z ∧ z≤a.2:=hx
 have s:(0:ℝ)<S:=by exact_mod_cast hs
 have pos:(0:ℝ)≤(S:ℝ)^2:=sq_nonneg _
 have ee: (S:ℝ)*x⁻¹=(S:ℝ)^2*(1/z):=by dsimp [z];rw [one_div,mul_inv_rev]; field_simp [ne_of_gt s]
 rcases chk with ⟨lpos,hL,hU⟩|⟨uneg,hL,hU⟩
 · have al:(0:ℝ)<a.1:=by exact_mod_cast lpos
   have zz:=lt_of_lt_of_le al h.1
   have au:=lt_of_lt_of_le zz h.2
   have l : (c.1:ℝ)≤(S:ℝ)^2/(a.2:ℝ):= (le_div_iff₀ au).mpr (by exact_mod_cast hL)
   have u : (S:ℝ)^2/(a.1:ℝ)≤c.2:= (div_le_iff₀ al).mpr (by exact_mod_cast hU)
   have m1:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le zz h.2) pos
   have m2:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le al h.1) pos
   unfold Holds;rw [ee];refine ⟨⟨l.trans (by simpa [div_eq_mul_inv] using m1),(by simpa [div_eq_mul_inv] using m2.trans (by simpa [div_eq_mul_inv] using u))⟩,?_⟩
   intro hx;unfold z at zz;rw [hx,mul_zero] at zz;exact (lt_irrefl _ zz)
 · have au:(a.2:ℝ)<0:=by exact_mod_cast uneg
   have zz:=lt_of_le_of_lt h.2 au
   have al:=lt_of_le_of_lt h.1 zz
   have l : (c.1:ℝ)≤(S:ℝ)^2/(a.2:ℝ):=(le_div_iff_of_neg au).mpr (by exact_mod_cast hL)
   have u : (S:ℝ)^2/(a.1:ℝ)≤c.2:=(div_le_iff_of_neg al).mpr (by exact_mod_cast hU)
   have m1:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_neg_of_le au h.2) pos
   have m2:=mul_le_mul_of_nonneg_left (one_div_le_one_div_of_neg_of_le zz h.1) pos
   unfold Holds;rw [ee];refine ⟨⟨l.trans (by simpa [div_eq_mul_inv] using m1),(by simpa [div_eq_mul_inv] using m2.trans (by simpa [div_eq_mul_inv] using u))⟩,?_⟩
   intro hx;unfold z at zz;rw [hx,mul_zero] at zz;exact (lt_irrefl _ zz)
#print axioms times_sound
#print axioms inv_sound
end
end StructureCompetition.Physical45.CompensationRoots.BoxCheck
