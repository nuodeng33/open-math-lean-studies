import QuestBoard

namespace Quest
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def close (m a b c d : Nat) : Nat := (4*m-a-b-c-d)%m
def violates (m a b c d e t : Nat) : Bool :=
  let x := t*a%m
  let y := t*b%m
  let z := t*c%m
  let w := t*d%m
  let h := t*e%m
  x*y*z*w*h != 0 && (x+y+z+w+h == m || x+y+z+w+h == 4*m)

def code (a b c d : Nat) : Nat :=
  a + 128*(b + 128*(c + 128*d))

def check (D r i j k t : Nat) (table : List Nat) : Bool :=
  let m := 19*D
  let a := (D/6)+D*i
  let b := (D/6)+D*j
  let c := r+D*k
  let d := close m D a b c
  decide (i>j) || (D==6 && (if r==1 then decide (b>c) else decide (c>d))) ||
    violates m D a b c d t || table.contains (code a b c d)

def block (D r i key : Nat) (table : List Nat) : Prop :=
  ∀ j k : Fin 19, check D r i j.val k.val (token key (19*j.val+k.val)) table = true

instance decBlock (D r i key : Nat) (table : List Nat) : Decidable (block D r i key table) := by
  unfold block
  infer_instance

def tableOK (D r : Nat) (keys table : List Nat) : Prop :=
  ∀ i : Fin 19, block D r i.val (keys[i.val]?.getD 0) table

instance decOK (D r : Nat) (keys table : List Nat) : Decidable (tableOK D r keys table) := by
  unfold tableOK
  infer_instance

theorem fromTable {D r : Nat} {keys table : List Nat}
    (h : tableOK D r keys table) (i j k : Fin 19)
    (ord : i.val ≤ j.val) (a b c d : Nat)
    (ha : a = D/6+D*i.val) (hb : b = D/6+D*j.val) (hc : c = r+D*k.val)
    (hd : d = close (19*D) D a b c)
    (order : D=6 → ((r=1 → b ≤ c) ∧ (r≠1 → c ≤ d)))
    (ok : ∀ t, violates (19*D) D a b c d t = false) :
    code a b c d ∈ table := by
  have hq := h i j k
  simp only [check,←ha,←hb,←hc,←hd,ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.contains_iff_mem] at hq
  split at hq <;> simp only [decide_eq_true_eq] at hq <;> grind

end Quest
