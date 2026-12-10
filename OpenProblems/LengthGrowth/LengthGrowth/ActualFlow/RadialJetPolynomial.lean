import LengthGrowth.ActualFlow.GraphConservationChecks

noncomputable section
namespace LengthGrowth.RadialWiener

structure JetTerm where
  coefficient : ℤ
  angularHeight : ℕ
  slope : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
deriving DecidableEq

def JetTerm.value (e:JetTerm) (h p q c d:ℝ) :=
  e.coefficient*h^e.angularHeight*p^e.slope*q^e.second*c^e.third*d^e.fourth

def JetTerm.degree (e:JetTerm) := e.angularHeight+e.slope+e.second+e.third+e.fourth
def JetTerm.excess (e:JetTerm) := e.second+2*e.third+3*e.fourth

def speedSq (r p:ℝ):=r^2+p^2
def speedSq₁ (r p q:ℝ):=2*r*p+2*p*q
def speedSq₂ (r p q c:ℝ):=2*p^2+2*r*q+2*q^2+2*p*c
def curvatureNum (r p q:ℝ):=r^2+2*p^2-r*q
def curvatureNum₁ (r p q c:ℝ):=2*r*p+3*p*q-r*c
def curvatureNum₂ (r p q c d:ℝ):=2*p^2+2*r*q+3*q^2+2*p*c-r*d

def forceNum (r p q c d:ℝ) :=
  let W:=speedSq r p
  let A:=curvatureNum r p q
  2*W^2*curvatureNum₂ r p q c d-7*W*speedSq₁ r p q*curvatureNum₁ r p q c-
    3*W*speedSq₂ r p q c*A+9*A*(speedSq₁ r p q)^2+A^3

def radialRhs (h p q c d:ℝ) :=
  forceNum (1+h) p q c d/(2*(1+h)*(speedSq (1+h) p)^4)-(1+h)/2

def jetTerms : List JetTerm := [
    ⟨9,0,0,2,0,0⟩,
    ⟨12,0,1,0,1,0⟩,
    ⟨8,0,2,0,0,0⟩,
    ⟨8,1,0,0,0,1⟩,
    ⟨20,1,0,1,0,0⟩,
    ⟨6,2,0,0,0,0⟩,
    ⟨5,0,0,3,0,0⟩,
    ⟨20,0,1,1,1,0⟩,
    ⟨4,0,2,0,0,1⟩,
    ⟨-30,0,2,1,0,0⟩,
    ⟨36,1,0,2,0,0⟩,
    ⟨48,1,1,0,1,0⟩,
    ⟨32,1,2,0,0,0⟩,
    ⟨52,2,0,0,0,1⟩,
    ⟨130,2,0,1,0,0⟩,
    ⟨44,3,0,0,0,0⟩,
    ⟨-72,0,2,2,0,0⟩,
    ⟨4,0,3,0,1,0⟩,
    ⟨40,0,4,0,0,0⟩,
    ⟨15,1,0,3,0,0⟩,
    ⟨60,1,1,1,1,0⟩,
    ⟨44,1,2,0,0,1⟩,
    ⟨-10,1,2,1,0,0⟩,
    ⟨54,2,0,2,0,0⟩,
    ⟨72,2,1,0,1,0⟩,
    ⟨72,2,2,0,0,0⟩,
    ⟨148,3,0,0,0,1⟩,
    ⟨370,3,0,1,0,0⟩,
    ⟨141,4,0,0,0,0⟩,
    ⟨-30,0,2,3,0,0⟩,
    ⟨20,0,3,1,1,0⟩,
    ⟨10,0,4,0,0,1⟩,
    ⟨90,0,4,1,0,0⟩,
    ⟨-144,1,2,2,0,0⟩,
    ⟨8,1,3,0,1,0⟩,
    ⟨80,1,4,0,0,0⟩,
    ⟨15,2,0,3,0,0⟩,
    ⟨60,2,1,1,1,0⟩,
    ⟨156,2,2,0,0,1⟩,
    ⟨270,2,2,1,0,0⟩,
    ⟨36,3,0,2,0,0⟩,
    ⟨48,3,1,0,1,0⟩,
    ⟨160,3,2,0,0,0⟩,
    ⟨242,4,0,0,0,1⟩,
    ⟨605,4,0,1,0,0⟩,
    ⟨258,5,0,0,0,0⟩,
    ⟨24,0,4,2,0,0⟩,
    ⟨-8,0,5,0,1,0⟩,
    ⟨-4,0,6,0,0,0⟩,
    ⟨-30,1,2,3,0,0⟩,
    ⟨20,1,3,1,1,0⟩,
    ⟨58,1,4,0,0,1⟩,
    ⟨210,1,4,1,0,0⟩,
    ⟨-72,2,2,2,0,0⟩,
    ⟨4,2,3,0,1,0⟩,
    ⟨76,2,4,0,0,0⟩,
    ⟨5,3,0,3,0,0⟩,
    ⟨20,3,1,1,1,0⟩,
    ⟨276,3,2,0,0,1⟩,
    ⟨650,3,2,1,0,0⟩,
    ⟨9,4,0,2,0,0⟩,
    ⟨12,4,1,0,1,0⟩,
    ⟨292,4,2,0,0,0⟩,
    ⟨250,5,0,0,0,1⟩,
    ⟨625,5,0,1,0,0⟩,
    ⟨295,6,0,0,0,0⟩,
    ⟨8,0,6,0,0,1⟩,
    ⟨20,0,6,1,0,0⟩,
    ⟨120,2,4,0,0,1⟩,
    ⟨300,2,4,1,0,0⟩,
    ⟨120,3,4,0,0,0⟩,
    ⟨280,4,2,0,0,1⟩,
    ⟨700,4,2,1,0,0⟩,
    ⟨336,5,2,0,0,0⟩,
    ⟨168,6,0,0,0,1⟩,
    ⟨420,6,0,1,0,0⟩,
    ⟨216,7,0,0,0,0⟩,
    ⟨-1,0,8,0,0,0⟩,
    ⟨24,1,6,0,0,1⟩,
    ⟨60,1,6,1,0,0⟩,
    ⟨24,2,6,0,0,0⟩,
    ⟨120,3,4,0,0,1⟩,
    ⟨300,3,4,1,0,0⟩,
    ⟨150,4,4,0,0,0⟩,
    ⟨168,5,2,0,0,1⟩,
    ⟨420,5,2,1,0,0⟩,
    ⟨224,6,2,0,0,0⟩,
    ⟨72,7,0,0,0,1⟩,
    ⟨180,7,0,1,0,0⟩,
    ⟨99,8,0,0,0,0⟩,
    ⟨2,0,8,0,0,1⟩,
    ⟨5,0,8,1,0,0⟩,
    ⟨2,1,8,0,0,0⟩,
    ⟨24,2,6,0,0,1⟩,
    ⟨60,2,6,1,0,0⟩,
    ⟨32,3,6,0,0,0⟩,
    ⟨60,4,4,0,0,1⟩,
    ⟨150,4,4,1,0,0⟩,
    ⟨84,5,4,0,0,0⟩,
    ⟨56,6,2,0,0,1⟩,
    ⟨140,6,2,1,0,0⟩,
    ⟨80,7,2,0,0,0⟩,
    ⟨18,8,0,0,0,1⟩,
    ⟨45,8,0,1,0,0⟩,
    ⟨26,9,0,0,0,0⟩,
    ⟨2,1,8,0,0,1⟩,
    ⟨5,1,8,1,0,0⟩,
    ⟨3,10,0,0,0,0⟩,
    ⟨3,2,8,0,0,0⟩,
    ⟨8,3,6,0,0,1⟩,
    ⟨20,3,6,1,0,0⟩,
    ⟨12,4,6,0,0,0⟩,
    ⟨12,5,4,0,0,1⟩,
    ⟨30,5,4,1,0,0⟩,
    ⟨18,6,4,0,0,0⟩,
    ⟨8,7,2,0,0,1⟩,
    ⟨20,7,2,1,0,0⟩,
    ⟨12,8,2,0,0,0⟩,
    ⟨2,9,0,0,0,1⟩,
    ⟨5,9,0,1,0,0⟩]

/-- Coefficient certificate for the error after subtracting the entire
linearized radial operator. All terms have at least two height factors,
and at most three derivative powers beyond one per factor. -/
theorem jet_orders : jetTerms.all (fun e=>decide (2≤e.degree ∧ e.excess≤3))=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem jet_expansion (h p q c d:ℝ) (radius:0<1+h) :
    radialRhs h p q c d-(-d-(5/2)*q-2*h)=
      (jetTerms.map (fun e=>e.value h p q c d)).sum/(2*(1+h)*(speedSq (1+h) p)^4) := by
  have ns:speedSq (1+h) p≠0:=by unfold speedSq;positivity
  unfold radialRhs
  field_simp [ns,radius.ne']
  unfold jetTerms
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,JetTerm.value]
  unfold forceNum speedSq speedSq₁ speedSq₂ curvatureNum curvatureNum₁ curvatureNum₂
  push_cast
  ring

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.jet_expansion
