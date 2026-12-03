import SolitonClassification.CurvatureJetParameters

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.IntrinsicRecognition
set_option backward.isDefEq.respectTransparency false

def minor (f g : ℝ→ℝ) (s : ℝ) := f s*deriv g s-deriv f s*g s
def fitA (f g h : ℝ→ℝ) (s : ℝ) := minor h g s/minor f g s
def fitB (f g h : ℝ→ℝ) (s : ℝ) := minor f h s/minor f g s
def wronskian (f g h : ℝ→ℝ) (s : ℝ) :=
  minor f g s*deriv (deriv h) s-(f s*deriv (deriv g) s-deriv (deriv f) s*g s)*deriv h s+
    (deriv f s*deriv (deriv g) s-deriv (deriv f) s*deriv g s)*h s

private theorem minor_deriv (f g : ℝ→ℝ) (s : ℝ)
    (df : DifferentiableAt ℝ f s) (dg : DifferentiableAt ℝ g s)
    (d2f : DifferentiableAt ℝ (deriv f) s) (d2g : DifferentiableAt ℝ (deriv g) s) :
    HasDerivAt (minor f g) (f s*deriv (deriv g) s-deriv (deriv f) s*g s) s := by
  convert! (df.hasDerivAt.mul d2g.hasDerivAt).sub (d2f.hasDerivAt.mul dg.hasDerivAt) using 1
  ring

theorem fit_derivatives (f g h : ℝ→ℝ) (s : ℝ)
    (df : DifferentiableAt ℝ f s) (dg : DifferentiableAt ℝ g s) (dh : DifferentiableAt ℝ h s)
    (d2f : DifferentiableAt ℝ (deriv f) s) (d2g : DifferentiableAt ℝ (deriv g) s)
    (d2h : DifferentiableAt ℝ (deriv h) s) (nz : minor f g s≠0) :
    HasDerivAt (fitA f g h) (-g s*wronskian f g h s/minor f g s^2) s ∧
    HasDerivAt (fitB f g h) (f s*wronskian f g h s/minor f g s^2) s := by
  have dfg:=minor_deriv f g s df dg d2f d2g
  have dhg:=minor_deriv h g s dh dg d2h d2g
  have dfh:=minor_deriv f h s df dh d2f d2h
  constructor
  · convert! dhg.div dfg nz using 1
    dsimp only [wronskian,minor]
    ring
  · convert! dfh.div dfg nz using 1
    dsimp only [wronskian,minor]
    ring

theorem fit_identity (f g h : ℝ→ℝ) (s : ℝ) (nz : minor f g s≠0) :
    h s=fitA f g h s*f s+fitB f g h s*g s := by
  dsimp only [fitA,fitB]
  field_simp [nz]
  dsimp only [minor]
  ring

theorem regular_interval {f g h : ℝ→ℝ} {x y z : ℝ} (hz : z∈Ioo x y)
    (df : DifferentiableOn ℝ f (Ioo x y)) (dg : DifferentiableOn ℝ g (Ioo x y))
    (dh : DifferentiableOn ℝ h (Ioo x y)) (d2f : DifferentiableOn ℝ (deriv f) (Ioo x y))
    (d2g : DifferentiableOn ℝ (deriv g) (Ioo x y)) (d2h : DifferentiableOn ℝ (deriv h) (Ioo x y))
    (nz : ∀s∈Ioo x y,minor f g s≠0) (W : ∀s∈Ioo x y,wronskian f g h s=0) :
    ∀s∈Ioo x y,h s=fitA f g h z*f s+fitB f g h z*g s := by
  have d (s : ℝ) (hs : s∈Ioo x y) : HasDerivAt (fitA f g h) 0 s ∧ HasDerivAt (fitB f g h) 0 s := by
    have ds {p : ℝ→ℝ} (l : DifferentiableOn ℝ p (Ioo x y)) :=
      (l s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    simpa only [W s hs,mul_zero,zero_div] using fit_derivatives f g h s
      (ds df) (ds dg) (ds dh) (ds d2f) (ds d2g) (ds d2h) (nz s hs)
  intro s hs
  have ca:=isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
    (fun t ht=>(d t ht).1.differentiableAt.differentiableWithinAt) (fun t ht=>(d t ht).1.deriv) hs hz
  have cb:=isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo x y).isPreconnected
    (fun t ht=>(d t ht).2.differentiableAt.differentiableWithinAt) (fun t ht=>(d t ht).2.deriv) hs hz
  simpa only [ca,cb] using fit_identity f g h s (nz s hs)

#print axioms regular_interval
end ClosedSimilarity.IntrinsicRecognition
