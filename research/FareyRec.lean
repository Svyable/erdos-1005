import Init

namespace Erdos1005Finite

/-- Wang–Xie–Zhao, arXiv:2608.15681, Theorem 1.3. -/
def U (n : Nat) : Nat :=
  n/4 + (if n%4=0 then 1 else if n%4=3 then 4 else 2)

def exceptions : List Nat :=
  [7,9,11,15,19,23,25,27,31,35,39,49,51,63,91]

def formula (n : Nat) : Nat :=
  U n - (if n=15 ∨ n=27 then 2 else if n∈exceptions then 1 else 0)

/-- Reduced numerator/denominator pairs; order is exact cross multiplication. -/
def Fraction := Nat × Nat

def fareyTail (n : Nat) : Nat → Fraction → Fraction → List Fraction
  | 0, _, _ => []
  | fuel+1, (a,b), (c,d) =>
    (c,d)::(if c=d then [] else
      let k := (n+b)/d
      fareyTail n fuel (c,d) (k*c-a,k*d-b))

def fractions (n : Nat) : List Fraction :=
  (0,1)::fareyTail n (n*n+1) (0,1) (1,n)

def bad (x y : Fraction) : Bool :=
  decide (x.1<y.1 ∧ y.2<x.2 ∨ y.1<x.1 ∧ x.2<y.2)

/-- For a fixed left endpoint, examine only pairs that could improve
    the incumbent. The distance counts strictly intervening fractions. -/
def improve (x : Fraction) (ys : List Fraction) (distance bound : Nat) : Nat :=
  match ys with
  | [] => bound
  | y::tail =>
    if distance ≥ bound then bound
    else if bad x y then distance
    else improve x tail (distance+1) bound

def minDistance : List Fraction → Nat → Nat
  | [], bound => bound
  | x::xs, bound => minDistance xs (improve x xs 0 bound)

def fComputed (n : Nat) : Nat :=
  let fs := fractions n
  minDistance fs (U n+1)

/-- Every oppositely ordered increasing pair has the indicated orientation. -/
theorem bad_orientation {a b c d : Nat} (_hb : 0<b) (_hd : 0<d)
    (horder : a*d<c*b)
    (hbad : a<c ∧ d<b ∨ c<a ∧ b<d) :
    a<c ∧ d<b := by
  rcases hbad with h | ⟨hca,hbd⟩
  · exact h
  · have h1 := Nat.mul_le_mul (show c≤a by omega) (show b≤d by omega)
    omega

/-- The compressed endpoint (a+1)/(b-1) lies no farther right
    than the right endpoint of a badly ordered pair. -/
theorem compressed_right {a b c d : Nat} (hb : 0<b) (hd : 0<d)
    (horder : a*d<c*b)
    (hbad : a<c ∧ d<b ∨ c<a ∧ b<d) :
    (a+1)*d ≤ c*(b-1) := by
  obtain ⟨hac,hdb⟩ := bad_orientation hb hd horder hbad
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Every rational strictly between the left endpoint and compressed
    endpoint lies strictly between the original endpoints. -/
theorem compressed_between {a b c d u v : Nat}
    (hb : 1<b) (hd : 0<d) (_hv : 0<v)
    (horder : a*d<c*b)
    (hbad : a<c ∧ d<b ∨ c<a ∧ b<d)
    (hleft : a*v<u*b) (hright : u*(b-1)<(a+1)*v) :
    a*v<u*b ∧ u*d<c*v := by
  refine ⟨hleft,?_⟩
  have hc := compressed_right (by omega) hd horder hbad
  have h1 := Nat.mul_lt_mul_of_pos_right hright hd
  have h2 := Nat.mul_le_mul_right v hc
  rw [Nat.mul_right_comm u (b-1) d, Nat.mul_right_comm (a+1) v d] at h1
  rw [Nat.mul_right_comm c (b-1) v] at h2
  have h3 := Nat.lt_of_lt_of_le h1 h2
  exact Nat.lt_of_mul_lt_mul_right h3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_values :
    (List.range 12).map (fun i => fComputed (i+4)) =
    (List.range 12).map (fun i => formula (i+4)) := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exception_values_small :
    ([7,9,11,15,19,23,25,27,31,35,39] : List Nat).map fComputed =
    ([7,9,11,15,19,23,25,27,31,35,39] : List Nat).map formula := by rfl

#print axioms exception_values_small
#print axioms bad_orientation
#print axioms compressed_right
#print axioms compressed_between
#print axioms first_values

/-
BLOCKED (all n >= 4): bridge fComputed to Erdos1005.f;
formalize Wang–Xie–Zhao Theorem 3.1 quantitative interval lower bound,
Theorem 4.1 central intervals, and the finite exact checks through
n=5504797. The recurrence completeness and the bounded-minimum search bridge to the
set-cardinality definition remain unproved. Only the displayed finite
computed-list equalities are certified; no all-n formula is asserted.
-/
end Erdos1005Finite
