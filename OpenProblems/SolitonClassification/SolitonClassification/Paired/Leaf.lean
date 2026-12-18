import SolitonClassification.Paired.Estimates

/-! # Physical arcs with free endpoint support -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

theorem hgt_box {a ω₀ : ℝ} (b : Band a ω₀) (x : ℝ) : Box a (hgt x) :=
  b.rect (Real.sqrt_nonneg _) (by simpa only [Real.sqrt_one,hgt] using Real.sqrt_le_sqrt (sin_le_one x))

def regularTax (a ω₀ u : ℝ) := tax a ω₀ (√(min u 1))

theorem tax_cont {a ω₀ : ℝ} (b : Band a ω₀) : Continuous (regularTax a ω₀) := by
  have aux (u : ℝ) : Box a (√(min u 1)) :=
    b.rect (Real.sqrt_nonneg _) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (min_le_right u 1))
  have s : ∀ u : ℝ, 2*D a*R a*y a (√(min u 1)) ≠ 0 := fun u =>
    (mul_pos (mul_pos (mul_pos two_pos b.base.dp) b.rp) (aux u).yp).ne'
  unfold regularTax tax adj tail r₂ F P y U W g L
  fun_prop (disch := exact s)

def primitive (a ω₀ v : ℝ) := ω₀*(∫ u in (0:ℝ)..v,regularTax a ω₀ u)

theorem dprimitive {a ω₀ : ℝ} (b : Band a ω₀) (x : ℝ) :
    HasDerivAt (primitive a ω₀) (ω₀*tax a ω₀ (hgt x)) (sin x) := by
  have c := tax_cont b
  have e : tax a ω₀ (hgt x)=regularTax a ω₀ (sin x) := by
    rw [regularTax,min_eq_left (sin_le_one x),hgt]
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_mul _

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- A monotone turning arc in dilation-one coordinates.
The support and the force are free at both endpoints. -/
structure Leaf (a ω₀ β : ℝ) where
  l : ℝ
  r : ℝ
  k : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  z : ℝ → ℝ
  θ : ℝ → ℝ
  band : Band a ω₀
  lr : l < r
  dk : ∀ s, HasDerivAt k (v s) s
  dv : ∀ s, HasDerivAt v (w s-k s^3/2) s
  dw : ∀ s, HasDerivAt w (k s*z s-β) s
  dz : ∀ s, HasDerivAt z (1-k s*w s) s
  dθ : ∀ s, HasDerivAt θ (k s) s
  kl : k l = 0
  kr : k r = 0
  left : θ l = 0
  right : θ r = ω₀*π
  kn : ∀ s ∈ Ioo l r, 0 ≤ k s
  θi : ∀ s ∈ Ioo l r, θ s ∈ Ioo 0 (ω₀*π)

namespace Leaf
variable {a ω₀ β : ℝ} (C : Leaf a ω₀ β)

def x (s : ℝ) := C.θ s/ω₀
def t (s : ℝ) := hgt (C.x s)
def f (s : ℝ) := C.k s/K a (C.t s)
def u (s : ℝ) := C.k s^2/2-E a ω₀ (C.t s)
def ξ (s : ℝ) := C.v s-V a ω₀ (C.t s) (cos (C.x s))
def ν (s : ℝ) := C.w s-F a (C.t s)
def η (s : ℝ) := C.z s-G a ω₀ (C.t s) (cos (C.x s))
def Q (s : ℝ) := C.w s-C.k s*source a (C.t s)
def error (s : ℝ) := 1-C.f s*(1+r₂ a (C.t s))
def det (s : ℝ) := C.ν s*C.ξ s-C.u s*C.η s

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem ck : Continuous C.k := continuous_iff_continuousAt.mpr fun s => (C.dk s).continuousAt
theorem cv : Continuous C.v := continuous_iff_continuousAt.mpr fun s => (C.dv s).continuousAt
theorem cw : Continuous C.w := continuous_iff_continuousAt.mpr fun s => (C.dw s).continuousAt
theorem cz : Continuous C.z := continuous_iff_continuousAt.mpr fun s => (C.dz s).continuousAt
theorem cθ : Continuous C.θ := continuous_iff_continuousAt.mpr fun s => (C.dθ s).continuousAt
theorem dx (s : ℝ) : HasDerivAt C.x (C.k s/ω₀) s := (C.dθ s).div_const ω₀
theorem cx : Continuous C.x := C.cθ.div_const ω₀
theorem ct : Continuous C.t := by unfold t hgt;have hx := C.cx;fun_prop
theorem xl : C.x C.l = 0 := by simp [x,C.left]
theorem xr : C.x C.r = π := by rw [x,C.right,mul_div_cancel_left₀ _ C.band.pos.ne']
theorem xi (hs : s ∈ Ioo C.l C.r) : C.x s ∈ Ioo (0:ℝ) π := by
  unfold x
  refine ⟨div_pos (C.θi s hs).1 C.band.pos,(div_lt_iff₀ C.band.pos).mpr ?_⟩
  rw [mul_comm]
  exact (C.θi s hs).2
theorem rect (hs : s ∈ Ioo C.l C.r) : Box a (C.t s) := C.band.atHgt (Ioo_subset_Icc_self (C.xi hs))
theorem Kp (hs : s ∈ Ioo C.l C.r) : 0 < K a (C.t s) :=
  C.band.Kp (C.rect hs) (hgt_pos (C.xi hs))
theorem knn (hs : s ∈ Icc C.l C.r) : 0 ≤ C.k s := by
  rcases hs.1.eq_or_lt with e|il
  · rw [←e,C.kl]
  rcases hs.2.eq_or_lt with e|ir
  · rw [e,C.kr]
  exact C.kn s ⟨il,ir⟩

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem du (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.u (C.k s*C.ξ s) s := by
  apply ((((C.dk s).pow 2).div_const 2).sub
    (C.band.derE (C.xi hs) (C.dx s))).congr_deriv
  unfold ξ t
  ring

theorem dξ (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.ξ (C.Q s-C.k s*C.u s) s := by
  apply ((C.dv s).sub (C.band.derV (C.xi hs) (C.dx s))).congr_deriv
  unfold Q u t
  ring

theorem dν (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.ν (C.k s*C.η s-β) s := by
  apply ((C.dw s).sub (C.band.derF (C.xi hs) (C.dx s))).congr_deriv
  unfold η t
  ring

theorem dη (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.η (C.error s-C.k s*C.ν s) s := by
  apply ((C.dz s).sub (C.band.derG (C.xi hs) (C.dx s))).congr_deriv
  unfold error f ν t
  ring

/-- The skew pairing leaves a single term in the angular rate. -/
theorem ddet (hs : s ∈ Ioo C.l C.r) :
    HasDerivAt C.det (C.Q s*C.ν s-C.u s*C.error s-β*C.ξ s) s := by
  apply (((C.dν hs).mul (C.dξ hs)).sub ((C.du hs).mul (C.dη hs))).congr_deriv
  ring

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem fpos (hs : s ∈ Ioo C.l C.r) : 0 ≤ C.f s :=
  div_nonneg (C.kn s hs) (C.Kp hs).le
theorem rescale (hs : s ∈ Ioo C.l C.r) : C.k s=C.f s*K a (C.t s) :=
  (div_mul_cancel₀ _ (C.Kp hs).ne').symm
theorem displacement (hs : s ∈ Ioo C.l C.r) : C.u s=(C.k s^2-K a (C.t s)^2)/2 := by
  rw [u,C.band.Eeq (C.rect hs)]
  ring
theorem residual (hs : s ∈ Ioo C.l C.r) : C.ν s=C.Q s+C.k s*r₁ a (C.t s)+
    (C.k s-K a (C.t s))*rho a (C.t s) := by
  rw [ν,C.band.Feq (C.rect hs),Q,r₁]
  ring

theorem cQ : Continuous C.Q := by
  have ck := C.ck
  have cw := C.cw
  have ct := C.ct
  unfold Q source b₁
  fun_prop

theorem cu : Continuous C.u := by
  have ck := C.ck
  have ct := C.ct
  unfold u E
  fun_prop

theorem cξ : Continuous C.ξ := by
  have cv := C.cv
  have ct := C.ct
  have cx := C.cx
  unfold ξ V J₁
  fun_prop

theorem cν : Continuous C.ν := by
  have cw := C.cw
  have ct := C.ct
  unfold ν F P L
  fun_prop

theorem cη : Continuous C.η := by
  have cz := C.cz
  have ct := C.ct
  have cx := C.cx
  unfold η G J₂
  fun_prop

theorem cdet : Continuous C.det := (C.cν.mul C.cξ).sub (C.cu.mul C.cη)

theorem tl : C.t C.l = 0 := by simp [t,hgt,C.xl]
theorem tr : C.t C.r = 0 := by simp [t,hgt,C.xr]
theorem ul : C.u C.l = 0 := by simp [u,C.kl,C.tl,E]
theorem ur : C.u C.r = 0 := by simp [u,C.kr,C.tr,E]

end Leaf

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.hgt_box
#print axioms ClosedSimilarity.Paired.tax_cont
#print axioms ClosedSimilarity.Paired.dprimitive
#print axioms ClosedSimilarity.Paired.Leaf.xi
#print axioms ClosedSimilarity.Paired.Leaf.Kp
#print axioms ClosedSimilarity.Paired.Leaf.du
#print axioms ClosedSimilarity.Paired.Leaf.dξ
#print axioms ClosedSimilarity.Paired.Leaf.dν
#print axioms ClosedSimilarity.Paired.Leaf.dη
#print axioms ClosedSimilarity.Paired.Leaf.ddet
#print axioms ClosedSimilarity.Paired.Leaf.fpos
#print axioms ClosedSimilarity.Paired.Leaf.rescale
#print axioms ClosedSimilarity.Paired.Leaf.displacement
#print axioms ClosedSimilarity.Paired.Leaf.residual
#print axioms ClosedSimilarity.Paired.Leaf.cdet
