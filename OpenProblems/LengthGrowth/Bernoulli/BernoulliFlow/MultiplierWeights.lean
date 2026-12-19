import BernoulliFlow.PositiveForm

/-! # Short polynomial weights for the differential comparison -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Bound

def r : ℝ := 0.835
def cur (u : ℝ) := 3*r*u
def vel (w : ℝ) := 3*r^2*w

def fA (u _w : ℝ) :=
  0.23433 + 0.06949*u^2 + (-0.43228)*u^4 + 0.37365*u^6
def dA (u w : ℝ) :=
  0.06949*(2*r*u*w) +
  (-0.43228)*(4*r*u^3*w) +
  0.37365*(6*r*u^5*w)

def fB (u _w : ℝ) :=
  0.17340*u + 0.01080*u^3 + (-0.18699)*u^5
def dB (u w : ℝ) :=
  0.17340*(1*r*w) +
  0.01080*(3*r*u^2*w) +
  (-0.18699)*(5*r*u^4*w)

def fC (u w : ℝ) :=
  (-0.94485)*u*w + (-3.34378)*u^3*w + 1.94656*u^5*w
def dC (u w : ℝ) :=
  (-0.94485)*(1*r*w^2+(-2)*r*u^4) +
  (-3.34378)*(3*r*u^2*w^2+(-2)*r*u^6) +
  1.94656*(5*r*u^4*w^2+(-2)*r*u^8)

def fD (u w : ℝ) :=
  (-0.72310)*w + 0.10880*u^2*w + (-1.03456)*u^4*w
def dD (u w : ℝ) :=
  (-0.72310)*((-2)*r*u^3) +
  0.10880*(2*r*u*w^2+(-2)*r*u^5) +
  (-1.03456)*(4*r*u^3*w^2+(-2)*r*u^7)

def fE (u w : ℝ) :=
  1.61666*u*w + (-0.62379)*u^3*w
def dE (u w : ℝ) :=
  1.61666*(1*r*w^2+(-2)*r*u^4) +
  (-0.62379)*(3*r*u^2*w^2+(-2)*r*u^6)

def fF (u w : ℝ) :=
  (-0.22177)*u*w + 0.02633*u^3*w
def dF (u w : ℝ) :=
  (-0.22177)*(1*r*w^2+(-2)*r*u^4) +
  0.02633*(3*r*u^2*w^2+(-2)*r*u^6)

def fG (u _w : ℝ) :=
  (-4.10579) + 8.01015*u^2 + (-3.56847)*u^4 + 0.22905*u^6
def dG (u w : ℝ) :=
  8.01015*(2*r*u*w) +
  (-3.56847)*(4*r*u^3*w) +
  0.22905*(6*r*u^5*w)

def fH (u _w : ℝ) :=
  (-11.51957)*u + 0.03773*u^3 + 0.11012*u^5
def dH (u w : ℝ) :=
  (-11.51957)*(1*r*w) +
  0.03773*(3*r*u^2*w) +
  0.11012*(5*r*u^4*w)

def fI (u w : ℝ) :=
  5.04787*u*w + 4.18159*u^3*w
def dI (u w : ℝ) :=
  5.04787*(1*r*w^2+(-2)*r*u^4) +
  4.18159*(3*r*u^2*w^2+(-2)*r*u^6)

def fJ (u w : ℝ) :=
  (-0.35523)*u*w + 0.08169*u^3*w
def dJ (u w : ℝ) :=
  (-0.35523)*(1*r*w^2+(-2)*r*u^4) +
  0.08169*(3*r*u^2*w^2+(-2)*r*u^6)

def fK (u w : ℝ) :=
  0.01612*w + (-0.80039)*u^2*w + 0.28010*u^4*w
def dK (u w : ℝ) :=
  0.01612*((-2)*r*u^3) +
  (-0.80039)*(2*r*u*w^2+(-2)*r*u^5) +
  0.28010*(4*r*u^3*w^2+(-2)*r*u^7)

def fL (u w : ℝ) :=
  0.85548*u*w + (-0.43694)*u^3*w
def dL (u w : ℝ) :=
  0.85548*(1*r*w^2+(-2)*r*u^4) +
  (-0.43694)*(3*r*u^2*w^2+(-2)*r*u^6)

def fM (u _w : ℝ) :=
  0.35041*u + (-0.56041)*u^3 + 0.20999*u^5
def dM (u w : ℝ) :=
  0.35041*(1*r*w) +
  (-0.56041)*(3*r*u^2*w) +
  0.20999*(5*r*u^4*w)

def fN (u _w : ℝ) :=
  0.48454*u + (-1.07775)*u^3 + 0.64217*u^5
def dN (u w : ℝ) :=
  0.48454*(1*r*w) +
  (-1.07775)*(3*r*u^2*w) +
  0.64217*(5*r*u^4*w)

end Bound

end Contraction

end BernoulliFlow
