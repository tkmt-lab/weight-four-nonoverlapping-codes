import Std

namespace R108.Terminal

abbrev Word := List Bool
abbrev Layer := Nat → List Word
abbrev Coeff := Nat → Nat → Nat

def joins (l r : Layer) (d i : Nat) : List Word :=
  (l i).flatMap (fun u => (r (d-i)).map (fun v => u ++ v))

def candidates (l r : Layer) (d : Nat) : List Word :=
  (List.range (d-1)).flatMap (fun j => joins l r d (j+1))

structure Split (n : Nat) where
  l : Layer
  r : Layer
  lenL : ∀ d w, w ∈ l d → 1 ≤ d ∧ d < n ∧ w.length = d
  lenR : ∀ d w, w ∈ r d → 1 ≤ d ∧ d < n ∧ w.length = d
  nodupL : ∀ d, (l d).Nodup
  nodupR : ∀ d, (r d).Nodup
  disjoint : ∀ d w, w ∈ l d → w ∉ r d
  firstLayer : (l 1 = [[false]] ∧ r 1 = [[true]]) ∨
          (l 1 = [[true]] ∧ r 1 = [[false]])
  cover : ∀ d, 2 ≤ d → d < n → ∀ w,
    (w ∈ l d ∨ w ∈ r d) ↔ w ∈ candidates l r d

def CutUnique {n : Nat} (p : Split n) : Prop :=
  ∀ d, 2 ≤ d → d ≤ n → ∀ i j, 0 < i → i < d → 0 < j → j < d →
    ∀ w, w ∈ joins p.l p.r d i → w ∈ joins p.l p.r d j → i = j

def fiber (ws : List Word) (z o : Nat) : Nat :=
  (ws.filter (fun w => (w.count false == z) && (w.count true == o))).length

def lhs {n : Nat} (p : Split n) (z o : Nat) := fiber (p.l (z+o)) z o
def rhs {n : Nat} (p : Split n) (z o : Nat) := fiber (p.r (z+o)) z o
def ends {n : Nat} (p : Split n) := (candidates p.l p.r n).eraseDups
def terminalCoeff {n : Nat} (p : Split n) := fiber (ends p)

def sumLt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumLt f j + f j

def mul (a b : Coeff) (z o : Nat) : Nat :=
  sumLt (fun i => sumLt (fun j => a i j * b (z-i) (o-j)) (o+1)) (z+1)

def unitCoeff (z o : Nat) : Nat := if z = 0 ∧ o = 0 then 1 else 0
def letters (z o : Nat) : Nat := if z+o = 1 then 1 else 0
def power (a : Coeff) : Nat → Coeff
  | 0 => unitCoeff
  | j+1 => mul (power a j) a

def den : Nat → Nat
  | 0 => 1
  | j+1 => (j+1) * den j

def mass (n : Nat) (a : Coeff) (z o : Nat) : Nat :=
  sumLt (fun j => (den n / (j+1)) * power a (j+1) z o) n

def both (n : Nat) (a b : Coeff) (z o : Nat) := mass n a z o + mass n b z o
def ProductThrough (n : Nat) (a b t : Coeff) : Prop :=
  ∀ z o, z+o ≤ n → mul a b z o + letters z o = a z o + b z o + t z o
def DataThrough (n : Nat) (a b t : Coeff) : Prop :=
  a 0 0 = 0 ∧ b 0 0 = 0 ∧ (∀ z o, z+o ≠ n → t z o = 0) ∧ ProductThrough n a b t
def Balance (n : Nat) (a b t : Coeff) : Prop :=
  ∀ z o, z+o ≤ n → both n a b z o + den n * t z o = mass n letters z o

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | d+1, j+1 => choose d j + choose d (j+1)

def full (k : Nat) := 4*k+2
def zerosHalf (k : Nat) := 2*k-1
def Result (k : Nat) (p : Split (full k)) : Prop :=
  let n := full k
  let z := zerosHalf k
  let a := lhs p
  let b := rhs p
  both n a b z 2 = den n * k ∧
    n * both n a b (2*z) 4 + n * den n * terminalCoeff p (2*z) 4 = den n * choose n 4

end R108.Terminal
