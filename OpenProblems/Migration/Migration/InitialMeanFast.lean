import Migration.InitialMeanEquation
import Migration.InitialMeanRadix

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

structure Stats where
  deg : ℕ
  cap : ℕ
  val : ℤ
deriving DecidableEq

namespace Stats
def scalar (v:ℤ) : Stats := ⟨0,v.natAbs,v⟩
def add (p q:Stats) : Stats := ⟨max p.deg q.deg,p.cap+q.cap,p.val+q.val⟩
def neg (p:Stats) : Stats := ⟨p.deg,p.cap,-p.val⟩
def mul (p q:Stats) : Stats := ⟨p.deg+q.deg,(p.deg+q.deg+1)*(p.cap*q.cap),p.val*q.val⟩
def shift (w n:ℕ) (p:Stats) : Stats := ⟨p.deg+n,p.cap,p.val <<< (w*n)⟩
end Stats

def summary (w:ℕ) (e:Expr) : Stats := ⟨e.bounds.1,e.bounds.2,e.bitPack w⟩
theorem summary_scalar (w:ℕ) (v:ℤ) : summary w (.scalar v)=Stats.scalar v := rfl
theorem summary_add (w:ℕ) (p q:Expr) : summary w (.add p q)=(summary w p).add (summary w q) := rfl
theorem summary_mul (w:ℕ) (p q:Expr) : summary w (.mul p q)=(summary w p).mul (summary w q) := rfl
theorem summary_neg (w:ℕ) (p:Expr) : summary w (.neg p)=(summary w p).neg := rfl
theorem summary_shift (w n:ℕ) (p:Expr) : summary w (.shift n p)=Stats.shift w n (summary w p) := rfl

def Table.direct (w:ℕ) (f:ℤ→ℤ→ℤ→ℤ) (k:ℤ) : Table→Stats
  | .entry a b=>Stats.scalar (f k a b)
  | .join n l r=>(l.direct w f k).add (Stats.shift w n (r.direct w f (k+n)))

theorem project_summary (w:ℕ) (f:ℤ→ℤ→ℤ→ℤ) (k:ℤ) (t:Table) :
    summary w (t.project f k)=t.direct w f k := by
  induction t generalizing k with
  | entry =>rfl
  | join n l r hl hr=>rw [Table.project,summary_add,summary_shift,hl,hr];rfl

abbrev StatsPair := Stats×Stats
def summaryPair (w:ℕ) (p:Pair) : StatsPair := (summary w p.1,summary w p.2)
def plusPair (p q:StatsPair) : StatsPair := (p.1.add q.1,p.2.add q.2)
def minusPair (p:StatsPair) : StatsPair := (p.1.neg,p.2.neg)
def timesPair (p q:StatsPair) : StatsPair :=
  ((p.1.mul q.1).add ((p.2.mul q.2).neg),(p.1.mul q.2).add (p.2.mul q.1))
def shiftPair (w n:ℕ) (p:StatsPair) : StatsPair := (Stats.shift w n p.1,Stats.shift w n p.2)
def scalePair (n:ℤ) (p:StatsPair) : StatsPair := ((Stats.scalar n).mul p.1,(Stats.scalar n).mul p.2)

def combine (w m b:ℕ) (A G dG R:StatsPair) : StatsPair :=
  plusPair (plusPair (plusPair (timesPair A G) (shiftPair w 500 (scalePair (2^115) dG)))
    (minusPair (shiftPair w (m+500) (.scalar (2^(115+b)),.scalar 0)))) (minusPair R)

def directPair (w:ℕ) (t:Table) : StatsPair :=
  (t.direct w (fun _ r _=>r) 0,t.direct w (fun _ _ i=>i) 0)
def directDeriv (w m:ℕ) (g:Table) : StatsPair :=
  (g.direct w (fun k _ i=> -k*i) (-(m:ℤ)),g.direct w (fun k r _=>k*r) (-(m:ℤ)))

theorem direct_summary (w m b:ℕ) (g r:Table) :
    summaryPair w (equation m b g r)=
      combine w m b (summaryPair w (angleSymbol referenceModes)) (directPair w g)
        (directDeriv w m g) (directPair w r) := by
  simp only [equation,combine,plusPair,minusPair,timesPair,shiftPair,scalePair,directPair,directDeriv,
    summaryPair,pairAdd,pairMul,pairNeg,pairShift,pairScale,pairScalar,asPair,angularDerivative,
    summary_add,summary_neg,summary_mul,summary_shift,summary_scalar,project_summary]

theorem zero_of_summary (e:Expr) (w:ℕ) (h:(summary w e).cap<2^w) (v:(summary w e).val=0) :
    e.poly=0 := by
  apply Expr.eq_zero_of_pack (b:=(2:ℤ)^w) (pow_ne_zero _ (by norm_num))
  · simpa [summary,Int.natAbs_pow] using h
  · exact (e.bitPack_eq w).symm.trans v

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
