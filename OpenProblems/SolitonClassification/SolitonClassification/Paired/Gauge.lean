import SolitonClassification.Paired.Green

/-! # A modified determinant for rotating profiles -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

def Z (s : ℝ) := mass a ω₀*sin (C.x s)*C.w s+amp a ω₀*cos (C.x s)*C.z s
def Λ (s : ℝ) := primitive a ω₀ (sin (C.x s))
def gauge (s : ℝ) := C.det s-β*C.Z s+β*C.k s-β*C.Λ s

theorem dΛ (s : ℝ) :
    HasDerivAt C.Λ (C.k s*cos (C.x s)*tax a ω₀ (C.t s)) s := by
  apply ((dprimitive C.band (C.x s)).comp s (C.dx s).sin).congr_deriv
  have w := C.band.pos
  unfold t
  field_simp

include C in
theorem quotient : mass a ω₀/ω₀=amp a ω₀-mix a ω₀ := by
  have w := C.band.pos
  unfold mass mix
  have i : d a*ω₀^2=ω₀^2-1 := by linarith [C.band.DX,C.band.eq]
  field_simp
  linarith only [congrArg (fun t => amp a ω₀*t) i]

theorem dZ (s : ℝ) : HasDerivAt C.Z
    (-(mix a ω₀)*cos (C.x s)*C.k s*C.w s-β*mass a ω₀*sin (C.x s)+amp a ω₀*cos (C.x s)) s := by
  apply ((((C.dx s).sin.const_mul (mass a ω₀)).mul (C.dw s)).add
    (((C.dx s).cos.const_mul (amp a ω₀)).mul (C.dz s))).congr_deriv
  have i : amp a ω₀/ω₀=mass a ω₀ := rfl
  have j := C.quotient
  rw [div_eq_mul_inv] at i j ⊢
  linarith only [congrArg (fun t => t*cos (C.x s)*C.k s*C.w s) j,
    congrArg (fun t => t*sin (C.x s)*C.k s*C.z s) i]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem dgauge (hs : s ∈ Ioo C.l C.r) : HasDerivAt C.gauge
    (density a ω₀ β (C.t s) (C.k s) (C.f s) (C.Q s) (C.ν s) (cos (C.x s))) s := by
  apply ((((C.ddet hs).sub ((C.dZ s).const_mul β)).add ((C.dk s).const_mul β)).sub
    ((C.dΛ s).const_mul β)).congr_deriv
  have e : C.t s^2=sin (C.x s) := hgt_sq (Ioo_subset_Icc_self (C.xi hs))
  rw [C.displacement hs,ξ,splitV C.band (C.rect hs),density,←e,ν,tax,adjusted,error]
  ring

theorem cgauge : Continuous C.gauge := by
  have f : Continuous C.Λ := continuous_iff_continuousAt.mpr fun s => (C.dΛ s).continuousAt
  have g : Continuous C.Z := continuous_iff_continuousAt.mpr fun s => (C.dZ s).continuousAt
  exact ((C.cdet.sub (continuous_const.mul g)).add (continuous_const.mul C.ck)).sub
    (continuous_const.mul f)

theorem circle (hs : s ∈ Ioo C.l C.r) : cos (C.x s)^2=1-C.t s^4 := by
  have e : C.t s^2=sin (C.x s) := hgt_sq (Ioo_subset_Icc_self (C.xi hs))
  rw [show C.t s^4=(C.t s^2)^2 by ring,e]
  linarith [sin_sq_add_cos_sq (C.x s)]

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

def vol := ∫ s in C.l..C.r,C.t s^2
def bright := ∫ s in C.l..C.r,(C.k s*C.t s^2)^2
def gain := C.bend-C.bright

theorem work (p q y z : ℝ)
    (h : ∀ s ∈ Ioo C.l C.r,p*C.Q s^2+q*C.k s^2+y*(C.k s*C.t s^2)^2+z*C.t s^2 ≤
      density a ω₀ β (C.t s) (C.k s) (C.f s) (C.Q s) (C.ν s) (cos (C.x s))) :
    p*C.cost+q*C.bend+y*C.bright+z*C.vol ≤ C.gauge C.r-C.gauge C.l := by
  have i := continuous_const (y:=p) |>.mul (C.cQ.pow 2)
  have j := continuous_const (y:=q) |>.mul (C.ck.pow 2)
  have m := continuous_const (y:=y) |>.mul ((C.ck.mul (C.ct.pow 2)).pow 2)
  have l := continuous_const (y:=z) |>.mul (C.ct.pow 2)
  unfold cost bend bright vol
  erw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul q,
    ←intervalIntegral.integral_const_mul y,←intervalIntegral.integral_const_mul z,
    ←intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
    ←intervalIntegral.integral_add ((i.add j).intervalIntegrable _ _) (m.intervalIntegrable _ _),
    ←intervalIntegral.integral_add (((i.add j).add m).intervalIntegrable _ _) (l.intervalIntegrable _ _)]
  exact transport C.lr.le C.cgauge (((i.add j).add m).add l)
    (fun s hs => ⟨_,C.dgauge hs,h s hs⟩)

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem rough {M : ℝ} (m : C.M ≤ M) :
    0.06*C.cost-loss M*a^2*C.bend+
    β^2*(mass a ω₀*C.vol-((1.03*C.bend-0.36*C.bright)*mix a ω₀^2+0.041*C.vol)/3)
    ≤ C.gauge C.r-C.gauge C.l := by
  have j := C.work 0.06 (-(loss M)*a^2-β^2*1.03*mix a ω₀^2/3)
    (β^2*0.36*mix a ω₀^2/3) (β^2*(mass a ω₀-0.041/3))
  apply le_trans _ (j ?_)
  · exact le_of_eq (by ring)
  intro s hs
  have r := first_payment C.band (C.rect hs) (C.kn s hs) (C.circle hs)
    (C.rescale hs) (C.residual hs) β (C.fpos hs)
    (show C.f s ≤ 1+M/2 by linarith [C.f_upper C.captured hs]) (C.mn.trans m)
  unfold first at r
  exact le_trans (le_of_eq (by ring)) r

theorem refined {M : ℝ} (m : C.M ≤ M) (u : M ≤ 1/2) :
    0.156*C.cost-0.000188*a^2*C.bend+
    β^2*(mass a ω₀*C.vol-(1.56*C.gain*mix a ω₀^2+0.041*C.vol)/2)
    ≤ C.gauge C.r-C.gauge C.l := by
  have j := C.work 0.156 (-0.000188*a^2-β^2*1.56*mix a ω₀^2/2)
    (β^2*1.56*mix a ω₀^2/2) (β^2*(mass a ω₀-0.041/2))
  apply le_trans _ (j ?_)
  · unfold gain
    exact le_of_eq (by ring)
  intro s hs
  obtain ⟨i,w⟩ := ratio_first (C.fpos hs) (C.f_near C.captured hs) (m.trans u)
  have r := second_payment C.band (C.rect hs) (C.kn s hs) (C.circle hs)
    (C.rescale hs) (C.residual hs) β i w
  unfold second at r
  exact le_trans (le_of_eq (by ring)) r

end Leaf

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Leaf.dΛ
#print axioms ClosedSimilarity.Paired.Leaf.quotient
#print axioms ClosedSimilarity.Paired.Leaf.dZ
#print axioms ClosedSimilarity.Paired.Leaf.dgauge
#print axioms ClosedSimilarity.Paired.Leaf.cgauge
#print axioms ClosedSimilarity.Paired.Leaf.circle
#print axioms ClosedSimilarity.Paired.Leaf.work
#print axioms ClosedSimilarity.Paired.Leaf.rough
#print axioms ClosedSimilarity.Paired.Leaf.refined
