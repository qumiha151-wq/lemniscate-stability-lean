import Migration.LabelRateBase

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate
open LabelTable

def pairSum : List ℕ → List Row → ℕ
  | [] => fun _ => 0
  | x :: xs => fun rs =>
    match xs, rs with
    | y :: _, a :: b :: rest =>
      pairSum xs rest + (y-x) * (ticks b ^ 4 + ticks a ^ 4)
    | _, _ => 0

def rises : List ℕ → Bool
  | [] => true
  | x :: xs => (match xs with | [] => true | y :: _ => decide (x < y)) && rises xs

private theorem drops {α : Type} (q : List α) (d : α) (n : ℕ) (hn : n < q.length) :
    q.drop n = (q[n]?).getD d :: q.drop (n+1) := by
  induction n generalizing q with
  | zero => cases q with
    | nil => simp at hn
    | cons => rfl
  | succ n ih => cases q with
    | nil => simp at hn
    | cons a q => exact ih q (by simpa using hn)

private theorem rises_drop {q : List ℕ} (h : rises q = true) (n : ℕ) :
    rises (q.drop n) = true := by
  induction n generalizing q with
  | zero => exact h
  | succ n ih =>
    cases q with
    | nil => simp [rises]
    | cons x xs =>
      change rises (xs.drop n) = true
      apply ih
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [rises,Bool.and_eq_true] at h
        exact h.2

def tickAt (q : List ℕ) (i : ℕ) : ℕ := (q[i]?).getD 0
def timeStep (q : List ℕ) (i : ℕ) := tickAt q (i/2+1) - tickAt q (i/2)

theorem step_increases {q : List ℕ} (hr : rises q = true)
    {i : ℕ} (hi : i+1 < q.length) : tickAt q i < tickAt q (i+1) := by
  have h := rises_drop hr i
  rw [drops q 0 i (by omega),drops q 0 (i+1) hi,rises,Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- Reading the forward rows and knots in pairs gives exactly the
reversed-prefix tally. Each matched pair shares an interval width. -/
theorem paired_tally {q : List ℕ} (len : q.length = 228) (n : ℕ) (hn : n ≤ 227) :
    tally (timeStep q) (2*n) = pairSum (q.drop (227-n)) (rows.drop (2*(227-n))) := by
  induction n with
  | zero =>
    have e : rows.drop (2*(227-0)) = [] := List.drop_eq_nil_of_le (by rw [count])
    rw [e]
    have empty (t : List ℕ) : pairSum t [] = 0 := by
      cases t with
      | nil => rfl
      | cons x xs => cases xs <;> rfl
    rw [empty]
    rfl
  | succ n ih =>
    let k := 227-(n+1)
    have hk : 227-n = k+1 := by unfold k; omega
    have step := ih (by omega)
    rw [hk,show 2*(k+1) = 2*k+1+1 by omega] at step
    have hq : k+1 < q.length := by omega
    have hr : 2*k+1 < rows.length := by rw [count]; omega
    have qs : q.drop k = tickAt q k :: tickAt q (k+1) :: q.drop (k+1+1) := by
      rw [drops q 0 k (by omega),drops q 0 (k+1) hq]
      rfl
    let dummy : Row := ⟨0,1,0,1,0,1⟩
    have rs : rows.drop (2*k) = sample (2*k) :: sample (2*k+1) :: rows.drop (2*k+1+1) := by
      rw [drops rows dummy (2*k) (by omega),drops rows dummy (2*k+1) hr]
      rfl
    have next (x y : ℕ) (xs : List ℕ) (a b : Row) (rest : List Row) :
        pairSum (x::y::xs) (a::b::rest) =
          pairSum (y::xs) rest + (y-x) * (ticks b ^ 4 + ticks a ^ 4) := rfl
    change _ = pairSum (q.drop k) (rows.drop (2*k))
    rw [qs,rs,next,show 2*(n+1) = 2*n+1+1 by omega,tally,tally,
      show 453-2*n=2*k+1 by omega,show 453-(2*n+1)=2*k by omega,step]
    have e := drops q 0 (k+1) hq
    change q.drop (k+1) = tickAt q (k+1) :: q.drop (k+1+1) at e
    rw [e]
    unfold timeStep
    rw [show (2*k+1)/2=k by omega,show 2*k/2=k by omega,Nat.mul_add,Nat.add_assoc]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.step_increases
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelRate.paired_tally
