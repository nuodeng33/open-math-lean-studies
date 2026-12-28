import Ch10Closure.OneDirectionModel
import Mathlib.Data.List.GetD
namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
theorem od_map_get (z : List R) (i : Nat) : (z.map f).getD i 0=f (z.getD i 0) := by
  simpa only [map_zero] using (List.getD_map (l:=z) (d:=0) (n:=i) (f: R→S))
theorem od_map_add (p q : List R) : (listAdd p q).map f=listAdd (p.map f) (q.map f) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => cases q with
    | nil => rfl
    | cons b q => simp only [listAdd,List.map_cons,map_add,ih]
theorem od_map_scale (a : R) (p : List R) : (listScale a p).map f=listScale (f a) (p.map f) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [listScale,List.map_cons,map_mul] at *; rw [ih]
theorem od_map_mul (p q : List R) : (listMul p q).map f=listMul (p.map f) (q.map f) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [listMul,od_map_add,od_map_scale,List.map_cons,map_zero,ih]
theorem od_map_X (n : Nat) : (odX n : List R).map f=(odX n : List S) := by
  simp [odX,listMonom]
theorem od_map_slice (z : List R) (lo len : Nat) : (odSlice z lo len).map f=odSlice (z.map f) lo len := by
  simp [odSlice]
theorem od_map_form_aux (cs : List R) (bs : List (List R)) (acc : List R) :
 ((cs.zip bs).foldl (fun a p=>listAdd a (listScale p.1 p.2)) acc).map f=
 ((cs.map f).zip (bs.map (List.map f))).foldl (fun a p=>listAdd a (listScale p.1 p.2)) (acc.map f) := by
  induction cs generalizing bs acc with
  | nil => rfl
  | cons c cs ih => cases bs with
    | nil => rfl
    | cons b bs => simp only [List.zip_cons_cons,List.map_cons,List.foldl_cons,ih,od_map_add,od_map_scale]
theorem od_map_form (cs : List R) (bs : List (List R)) : (odForm cs bs).map f=odForm (cs.map f) (bs.map (List.map f)) := od_map_form_aux f cs bs []
theorem od_map_basisX (l : List Nat) : (l.map (odX : Nat→List R)).map (List.map f)=l.map (odX : Nat→List S) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,od_map_X,ih]
theorem od_map_L (z : List R) (h : R) : (odL z h).map f=odL (z.map f) (f h) := by
  simp only [odL,od_map_add,od_map_scale,od_map_X,map_neg,od_map_get]
theorem od_map_H (z : List R) : (odH z).map f=odH (z.map f) := by
  simp only [odH,od_map_add,od_map_X,od_map_form,od_map_slice,od_map_basisX]
theorem od_map_T (z : List R) (h : R) : (odT z h).map f=odT (z.map f) (f h) := by
  simp only [odT,od_map_mul,od_map_H,od_map_L]
theorem od_map_U (z : List R) : (odU z).map (List.map f)=odU (z.map f) := by
  simp only [odU,List.map_cons,List.map_nil,od_map_H,od_map_X]
theorem od_map_V (z : List R) (h : R) : (odV z h).map (List.map f)=odV (z.map f) (f h) := by
  simp only [odV,List.map_cons,List.map_append,List.map_nil,od_map_T,od_map_U,od_map_X]
theorem od_map_low : (odLow : List (List R)).map (List.map f)=(odLow : List (List S)) := od_map_basisX f _
theorem od_map_left (z : List R) (h : R) : (odLeft z h).map f=odLeft (z.map f) (f h) := by simp only [odLeft,od_map_add,od_map_T,od_map_form,od_map_slice,od_map_U]
theorem od_map_right (z : List R) (h : R) : (odRight z h).map f=odRight (z.map f) (f h) := by simp only [odRight,od_map_add,od_map_T,od_map_form,od_map_slice,od_map_U]
theorem od_map_A (z : List R) (h : R) : (odA z h).map f=odA (z.map f) (f h) := by simp only [odA,od_map_mul,od_map_left,od_map_right]
theorem od_map_C (z : List R) : (odC z).map f=odC (z.map f) := by simp only [odC,od_map_form,od_map_slice,od_map_low]
theorem od_map_G (z : List R) (h : R) : (odG z h).map f=odG (z.map f) (f h) := by
  simp only [odG,od_map_add,od_map_mul,od_map_H,od_map_L,od_map_C,List.map_cons,List.map_nil,od_map_get,od_map_form,od_map_slice,od_map_low]
theorem od_map_F (z : List R) (h : R) : (odF z h).map f=odF (z.map f) (f h) := by
  simp only [odF,od_map_add,od_map_A,od_map_scale,od_map_get,od_map_G,od_map_form,od_map_slice,od_map_V]
theorem od_map_Y (z : List R) (h : R) : (odY z h).map f=odY (z.map f) (f h) := by
  simp only [odY,od_map_add,od_map_mul,od_map_F,od_map_G,od_map_form,od_map_slice,od_map_V]
theorem od_toPoly_map (z : List R) : (toPoly z).map f=toPoly (z.map f) := by
  induction z with
  | nil => simp [toPoly]
  | cons a z ih => simp only [toPoly,List.map_cons,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,ih]
end
end Ch10Closure.OneDirection
