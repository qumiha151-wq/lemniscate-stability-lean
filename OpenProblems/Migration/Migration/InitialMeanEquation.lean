import Migration.InitialMeanBlock
import Migration.ConcreteAngleTable

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

abbrev Pair := Expr×Expr
def pairAdd (p q:Pair) : Pair := (.add p.1 q.1,.add p.2 q.2)
def pairNeg (p:Pair) : Pair := (.neg p.1,.neg p.2)
def pairMul (p q:Pair) : Pair :=
  (.add (.mul p.1 q.1) (.neg (.mul p.2 q.2)),.add (.mul p.1 q.2) (.mul p.2 q.1))
def pairShift (n:ℕ) (p:Pair) : Pair := (.shift n p.1,.shift n p.2)
def pairScale (n:ℤ) (p:Pair) : Pair := (.mul (.scalar n) p.1,.mul (.scalar n) p.2)
def pairScalar (n:ℤ) : Pair := (.scalar n,.scalar 0)

def symbolTerm (k:ℕ) (c s:ℤ) : Pair :=
  let r:ℤ:=k*c
  let i:ℤ:=k*s
  pairAdd (pairShift (500+k) (.scalar (-r),.scalar i))
    (pairShift (500-k) (.scalar r,.scalar i))

def baseSymbol : List Mode→Pair
  | []=>pairScalar 0
  | (k,c,s)::ms=>pairAdd (symbolTerm k (c*2^68) (s*2^68)) (baseSymbol ms)

def angleSymbol (modes:List Mode) : Pair :=
  pairAdd (baseSymbol modes) (pairAdd
    (symbolTerm 1 0 (113680087014457274194441*2^9))
    (symbolTerm 24 (69782410448738776397108433*2) 0))

def asPair (t:Table) : Pair :=
  (t.project (fun _ r _=>r) 0,t.project (fun _ _ i=>i) 0)

def angularDerivative (m:ℕ) (t:Table) : Pair :=
  (t.project (fun k _ i=> -k*i) (-(m:ℤ)),t.project (fun k r _=>k*r) (-(m:ℤ)))

def equation (m b:ℕ) (g residual:Table) : Pair :=
  let left:=pairAdd (pairMul (angleSymbol referenceModes) (asPair g))
    (pairShift 500 (pairScale (2^115) (angularDerivative m g)))
  pairAdd (pairAdd left (pairNeg (pairShift (m+500) (pairScalar (2^(115+b))))))
    (pairNeg (asPair residual))

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
