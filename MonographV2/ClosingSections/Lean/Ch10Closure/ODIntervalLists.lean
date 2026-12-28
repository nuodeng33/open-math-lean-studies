import Ch10Closure.ODIntervalCore
import Mathlib.Data.List.Forall2
namespace Ch10Closure.OneDirection
open ChapterSixVolume Ch10Closure.PromotionFullRank
abbrev SH (I:Ivl) (x:ℝ):Prop:=I.Holds scaleI x
abbrev LH (p:List Ivl) (q:List ℝ):Prop:=List.Forall₂ SH p q
abbrev LLH (p:List (List Ivl)) (q:List (List ℝ)):Prop:=List.Forall₂ LH p q
def iz : Ivl:=⟨0,0⟩
def io : Ivl:=⟨scaleI,scaleI⟩
def ih : Ivl:=DyadicIvl.ofFrac scaleI 1 2
 theorem iz_sound : SH iz 0:=by simp [SH,iz,DyadicIvl.Holds]
 theorem io_sound : SH io 1:=by simp [SH,io,DyadicIvl.Holds]
 theorem ih_sound : SH ih (1/2:ℝ):=by simpa [SH,ih] using (DyadicIvl.ofFrac_holds (S:=scaleI) (a:=1) (b:=2) (by decide))
def iAdd : List Ivl→List Ivl→List Ivl
 | [],q=>q
 | p,[]=>p
 | a::p,b::q=>a.add b::iAdd p q
def iScale (c:Ivl) (p:List Ivl):List Ivl:=p.map (DyadicIvl.mul scaleI c)
def iMul : List Ivl→List Ivl→List Ivl
 | [],_=>[]
 | a::p,q=>iAdd (iScale a q) (iz::iMul p q)
def iX (n:Nat):List Ivl:=List.replicate n iz++[io]
def iSlice (z:List Ivl) (lo len:Nat):List Ivl:=(z.drop lo).take len
def iForm (cs:List Ivl) (bs:List (List Ivl)):List Ivl:=(cs.zip bs).foldl (fun a p=>iAdd a (iScale p.1 p.2)) []
 theorem lhGet {p:List Ivl} {q:List ℝ} (h:LH p q) (i:Nat) : SH (p.getD i iz) (q.getD i 0) := by
  induction h generalizing i with
  | nil=>exact iz_sound
  | cons h₁ h₂ ih=>cases i with | zero=>exact h₁ | succ i=>exact ih i
 theorem iAdd_sound {p q:List Ivl} {x y:List ℝ} (hp:LH p x) (hq:LH q y):LH (iAdd p q) (listAdd x y):=by
  induction hp generalizing q y with
  | nil=>exact hq
  | cons ha hb ih=>
    cases hq with
    | nil=>exact List.Forall₂.cons ha hb
    | cons hc hd=>exact List.Forall₂.cons (DyadicIvl.add_holds ha hc) (ih hd)
 theorem iScale_sound {c:Ivl} {a:ℝ} {p:List Ivl} {x:List ℝ} (hc:SH c a) (hp:LH p x):LH (iScale c p) (listScale a x):=by
  induction hp with
  | nil=>exact List.Forall₂.nil
  | cons h₁ h₂ ih=>exact List.Forall₂.cons (DyadicIvl.mul_holds scaleI_pos hc h₁) ih
 theorem iMul_sound {p q:List Ivl} {x y:List ℝ} (hp:LH p x) (hq:LH q y):LH (iMul p q) (listMul x y):=by
  induction hp with
  | nil=>exact List.Forall₂.nil
  | cons ha hb ih=>exact iAdd_sound (iScale_sound ha hq) (List.Forall₂.cons iz_sound ih)
 theorem iX_sound (n:Nat):LH (iX n) (odX n : List ℝ):=by
  induction n with
  | zero=>exact List.Forall₂.cons io_sound List.Forall₂.nil
  | succ n ih=>exact List.Forall₂.cons iz_sound ih
 theorem lhDrop {p:List Ivl} {q:List ℝ} (h:LH p q) (n:Nat):LH (p.drop n) (q.drop n):=by
  induction n generalizing p q with
  | zero=>exact h
  | succ n ih=>cases h with | nil=>exact List.Forall₂.nil | cons h1 h2=>exact ih h2
 theorem lhTake {p:List Ivl} {q:List ℝ} (h:LH p q) (n:Nat):LH (p.take n) (q.take n):=by
  induction n generalizing p q with
  | zero=>exact List.Forall₂.nil
  | succ n ih=>cases h with | nil=>exact List.Forall₂.nil | cons h1 h2=>exact List.Forall₂.cons h1 (ih h2)
 theorem iSlice_sound {p:List Ivl} {q:List ℝ} (h:LH p q) (lo len:Nat):LH (iSlice p lo len) (odSlice q lo len):=lhTake (lhDrop h lo) len
 theorem iForm_fold_sound {p:List Ivl} {q:List ℝ} {B:List (List Ivl)} {b:List (List ℝ)} {A:List Ivl} {a:List ℝ}
    (hp:LH p q) (hb:LLH B b) (ha:LH A a):
    LH ((p.zip B).foldl (fun acc v=>iAdd acc (iScale v.1 v.2)) A) ((q.zip b).foldl (fun acc v=>listAdd acc (listScale v.1 v.2)) a):=by
  induction hp generalizing B b A a with
  | nil=>exact ha
  | cons hc hcs ih=>
    cases hb with
    | nil=>exact ha
    | cons hd hds=>exact ih hds (iAdd_sound ha (iScale_sound hc hd))
 theorem iForm_sound {p:List Ivl} {q:List ℝ} {B:List (List Ivl)} {b:List (List ℝ)} (hp:LH p q) (hb:LLH B b):LH (iForm p B) (odForm q b):=iForm_fold_sound hp hb List.Forall₂.nil
#print axioms iForm_sound
end Ch10Closure.OneDirection
