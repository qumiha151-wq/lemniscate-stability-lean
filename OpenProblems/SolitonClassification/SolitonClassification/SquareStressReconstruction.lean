import SolitonClassification.MeromorphicScalarEquation
import SolitonClassification.ComplexStressField
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Filter
open scoped Topology
namespace ClosedSimilarity.ComplexStress

def squareLogRate (g : ℂ→ℂ) (z : ℂ) := deriv g z/(2*g z)
def squareForceRatio (g : ℂ→ℂ) (z : ℂ) :=
  deriv (squareLogRate g) z + squareLogRate g z ^ 2 + g z/2
def squareCompanion (g : ℂ→ℂ) (z : ℂ) :=
  deriv (squareForceRatio g) z + squareLogRate g z * squareForceRatio g z
def squareRecover (a b : ℂ) (g : ℂ→ℂ) (z : ℂ) :=
  g z*(deriv (squareCompanion g) z-a+g z*squareForceRatio g z)/(b*squareLogRate g z)

theorem squareRecover_meromorphic (a b : ℂ) {g : ℂ→ℂ} {z : ℂ} (m : MeromorphicAt g z) :
    MeromorphicAt (squareRecover a b g) z := by
  unfold squareRecover squareCompanion squareForceRatio squareLogRate
  fun_prop (disch := assumption)

/-- Recover signed curvature from its square on one regular stress chart. -/
theorem squareRecover_germ {a b x : ℂ} (nb : b≠0) {k v F h g : ℂ→ℂ}
    (nk : k x≠0) (nv : v x≠0)
    (dk : ∀ᶠ z in 𝓝 x,HasDerivAt k (v z) z)
    (dv : ∀ᶠ z in 𝓝 x,HasDerivAt v (F z-k z^3/2) z)
    (dF : ∀ᶠ z in 𝓝 x,HasDerivAt F (k z*h z-b) z)
    (dh : ∀ᶠ z in 𝓝 x,HasDerivAt h (a-k z*F z) z)
    (germ : g=ᶠ[𝓝 x] fun z=>k z^2) :
    squareRecover a b g=ᶠ[𝓝 x] k := by
  have kn:=dk.self_of_nhds.continuousAt.eventually_ne nk
  have vn:=dv.self_of_nhds.continuousAt.eventually_ne nv
  have U : squareLogRate g=ᶠ[𝓝 x] fun z=>v z/k z := by
    filter_upwards [kn,germ,germ.deriv,dk] with z kz gz dsz kz'
    have ds : HasDerivAt (fun y=>k y^2) (2*k z*v z) z := by
      simpa [Pi.pow_def] using kz'.pow 2
    rw [squareLogRate,dsz,ds.deriv,gz]
    field_simp
  have B : squareForceRatio g=ᶠ[𝓝 x] fun z=>F z/k z := by
    filter_upwards [kn,U,U.deriv,dk,dv,germ] with z kz uz du kd vd gz
    have d:=vd.fun_div kd kz
    rw [squareForceRatio,uz,du,d.deriv,gz]
    field_simp
    ring
  have C : squareCompanion g=ᶠ[𝓝 x] fun z=>h z-b/k z := by
    filter_upwards [kn,U,B,B.deriv,dk,dF] with z kz uz bz db kd fd
    have d:=fd.fun_div kd kz
    rw [squareCompanion,uz,bz,db,d.deriv]
    field_simp
    ring
  filter_upwards [kn,vn,U,B,C.deriv,germ,dk,dh] with z kz vz uz bz dc gz kd hd
  have d:=hd.fun_sub ((hasDerivAt_const z b).fun_div kd kz)
  rw [squareRecover,uz,bz,dc,d.deriv,gz]
  field_simp
  ring

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.squareRecover_germ

