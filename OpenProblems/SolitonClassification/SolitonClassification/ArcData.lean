import SolitonClassification.BernoulliCubicLower

noncomputable section
open Set Real
namespace ClosedSimilarity.BernAdj

/-- All derivatives are with respect to arclength.  The angle x is two
thirds of the tangent turn from the centered left inflection. -/
structure ArcData where
  l : ℝ
  r : ℝ
  a : ℝ
  k : ℝ → ℝ
  v : ℝ → ℝ
  x : ℝ → ℝ
  d : ℝ → ℝ
  z : ℝ → ℝ
  y : ℝ → ℝ
  lr : l < r
  ha : 0 < a
  kl : k l = 0
  vl : 0 < v l
  xl : x l = 0
  xr : x r = π
  dl : d l = 0
  zl : z l = 0
  kp : ∀ s ∈ Ioo l r, 0 < k s
  xi : ∀ s ∈ Ioo l r, x s ∈ Ioo (0:ℝ) π
  dn : ∀ s ∈ Icc l r, 0 ≤ d s
  cmp : ∀ s ∈ Icc l r, 0 ≤ v s * sin (x s) - k s ^ 2 * cos (x s) / 3
  dk : ∀ s, HasDerivAt k (v s) s
  dv : ∀ s, HasDerivAt v (d s - 2 / 9 * k s ^ 3) s
  dx : ∀ s, HasDerivAt x (2 * k s / 3) s
  dd : ∀ s, HasDerivAt d (k s * z s) s
  dz : ∀ s, HasDerivAt z (y s - 11 / 6 * k s * d s) s
  dy : ∀ s, HasDerivAt y (-(5 / 3) * v s * d s) s

end ClosedSimilarity.BernAdj
