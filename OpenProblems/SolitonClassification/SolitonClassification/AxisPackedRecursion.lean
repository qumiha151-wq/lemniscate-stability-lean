import SolitonClassification.AxisPackedRadius

namespace ClosedSimilarity.AxisReturn.PackedDigits

def decode (H : ℤ) (t : ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => digit H t :: decode H (tail H t) n

lemma coeff_decode {H t : ℤ} {n j : ℕ} (hj : j < n) :
    coeff (decode H t n) j = read H t j := by
  induction n generalizing j t with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (by omega)

structure Series where
  c : List ℤ
  r : List ℤ

namespace Series

def scale (j : ℤ) (a : Series) : Series := ⟨a.c.map (j * ·), a.r.map (|j| * ·)⟩
def add (a b : Series) : Series := ⟨plus a.c b.c, plus a.r b.r⟩
def mul (H : ℤ) (N : ℕ) (a b : Series) : Series :=
  ⟨decode H (pack (2*H) a.c * pack (2*H) b.c) N,
    decode H (radiusValue (2*H) a.c a.r b.c b.r) N⟩

def bound (A : ℤ) (N : ℕ) (a : Series) : Bool :=
  a.c.length == N && a.r.length == N &&
    a.c.all (fun c => |c| ≤ A) && a.r.all (fun r => 0 ≤ r && r ≤ A)

/-- The witness arrays and RHS may have different trailing lengths.
At order N the square uses degrees 0 through N-1, other rows 0 through N. -/
def loop (square : Bool) (den : ℤ) (c r u v : List ℤ) (k : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => match c, r, u, v with
    | x::xs, y::ys, a::as, b::bs =>
      let d := if square then den else den*k
      decide (|d*x-a| + b ≤ d*y) && loop square den xs ys as bs (k+1) n
    | _, _, _, _ => false

def enclosed (square : Bool) (den : ℤ) (N : ℕ) (target rhs : Series) : Bool :=
  loop square den (if square then target.c else target.c.tail)
    (if square then target.r else target.r.tail) rhs.c rhs.r 1 N

end Series

/-- State Taylor rows in the stored order, including the two auxiliary rows. -/
structure Rows where
  k : Series
  v : Series
  p : Series
  q : Series
  b : Series
  angle : Series

def rowBounds (A : ℤ) (N : ℕ) (st : Rows) : Bool :=
  [st.k,st.v,st.p,st.q,st.b,st.angle].all (Series.bound A (N+1))

def stateCheck (H A S : ℤ) (N : ℕ) (st : Rows) (sq : Series) : Bool :=
  let prod := Series.mul H N
  let val := Series.enclosed false
  let zero : Series := ⟨List.replicate N 0,List.replicate N 0⟩
  let ident : Series := ⟨S*S :: List.replicate N 0,List.replicate (N+1) 0⟩
  decide (0 ≤ A ∧ 0 < S ∧ 3*((N:ℤ)+1)*A*A < H) && rowBounds A N st && sq.bound A N &&
    sq.enclosed true S N (prod st.k st.k) && val 1 N st.k (st.v.scale 8) &&
    val (16*S) N st.v (((prod sq st.k).scale (-1)).add ((st.p.scale (-2*S)).add ((prod st.b st.q).scale (-2)))) &&
    val S N st.p ((prod st.k st.q).scale (-1)) && val S N st.q (ident.add (prod st.k st.p)) &&
    val 1 N st.b zero && val 1 N st.angle st.k

def columnCheck (H A S : ℤ) (N : ℕ) (st : Rows) (sq : Series) (w : Rows) : Bool :=
  let prod := Series.mul H N
  let val := Series.enclosed false
  let zero : Series := ⟨List.replicate N 0,List.replicate N 0⟩
  rowBounds A N w && val 1 N w.k (w.v.scale 8) &&
    val (16*S) N w.v (((prod sq w.k).scale (-3)).add
      ((w.p.scale (-2*S)).add (((prod st.b w.q).add (prod st.q w.b)).scale (-2)))) &&
    val S N w.p (((prod st.k w.q).add (prod st.q w.k)).scale (-1)) &&
    val S N w.q ((prod st.k w.p).add (prod st.p w.k)) &&
    val 1 N w.b zero && val 1 N w.angle w.k

#print axioms coeff_decode
end ClosedSimilarity.AxisReturn.PackedDigits
