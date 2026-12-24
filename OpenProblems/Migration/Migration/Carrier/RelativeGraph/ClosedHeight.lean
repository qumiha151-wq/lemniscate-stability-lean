import Migration.Carrier.RelativeGraph.WholePeriod

/-! # The relative height balance on a full closed slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
variable {a b e f g h r m i j A B L x y z : ℝ}

variable {k v d U V F u w Y : ℝ}

/-- Spatial conservation of relative height density. Tangential transport
is a full derivative. The remaining two terms are the changes of the
arclength element and of the cutoff along the normal velocity. -/
theorem motion_identity (e : d=v+k*F) :
    d*(a^2*(r^2+f^2)/2) +
      ((w*i-F*j)*(r^2+f^2)/2 +
        a^2*(r*(U+w*f)+f*(V+w*g-k*F*f))) =
      action a r f U V +
        (k*F*a^2*(r^2-f^2)-F*j*(r^2+f^2))/2 +
        (v*density a r f + w*slopeDensity a i r f g)/2 := by
  rw [e,density,action,slopeDensity]
  ring

def variation (a j r f k F : ℝ) := (k*F*a^2*(r^2-f^2)-F*j*(r^2+f^2))/2

/-- The absolute cost only uses F in L². The normal derivative of a cutoff
may have the same small margin as its spatial derivatives. -/
theorem variation_bound (hu : 0≤u)
    (n : |j| ≤ u*a*(a+e)) :
    variation a j r f k F ≤ |F| * (|k| + u)*density a r f +
      |F| * u*e^2*(r^2+f^2) := by
  have b : |j|≤ u*(2*a^2+e^2) := n.trans (by
    rw [mul_assoc]; gcongr; nlinarith [sq_nonneg (a-e),sq_nonneg a,sq_nonneg e])
  have p : |r^2-f^2|≤r^2+f^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg r,sq_nonneg f]
  apply le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0:ℝ)≤2))
  apply le_trans (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num : (0:ℝ)≤2))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),
    abs_of_nonneg (by positivity : 0≤r^2+f^2)]
  calc
    _ ≤ (|k| * |F| * a^2*(r^2+f^2)+|F| *  (u*(2*a^2+e^2))*(r^2+f^2))/2 := by
      gcongr
    _ ≤ _ := by unfold density; apply sub_nonneg.mp; ring_nf; positivity

end

/-! ## Combining the normal and tangential estimates on a single arc -/

section
open intervalIntegral
variable {D G Y V P R : ℝ → ℝ} {l L c x y : ℝ}
variable {a i j m r f g h A B U T b e N k F Q ℓ : ℝ}
variable {W I Y₁ Y₂ X X₁ : ℝ → ℝ}

/-- A single local estimate including the stretching of the arclength
element and change of the spatial cutoff. -/
theorem integrand (d : Local a e i j m f g A B) (p : 0≤L)
    (w : HasDerivAt W i x) (i₁ : HasDerivAt I j x)
    (r₁ : HasDerivAt Y f x) (f₁ : HasDerivAt Y₁ g x) (g₁ : HasDerivAt Y₂ h x)
    (d₁ : HasDerivAt X U x) (d₂ : HasDerivAt X₁ T x)
    (wa : W x=a^2) (ix : I x=i) (ry : Y x=r) (ff : Y₁ x=f) (gg : Y₂ x=g)
    (eq : X x= -T+B) (z : X₁ x=h-A)
    (u : 0≤b) (n : |N| ≤ b*a*(a+e)) (v : |F| * (|k| + b)≤ℓ) :
    ∃ s, HasDerivAt (fun y => potential m (W y) (I y) (Y y) (Y₁ y) (Y₂ y) (X y) (X₁ y)) s x ∧
      action a r f (X x) U + variation a N r f k F + L*(density a r f + |slopeDensity a i r f g|) ≤
        s + cost m L*density a r f + (edge m L e r f g + |F| * b*e^2*(r^2+f^2)) +
          ℓ*density a r f := by
  obtain ⟨s,ds,bd⟩ := local_primitive d p w i₁ r₁ f₁ g₁ d₁ d₂ wa ix ry ff gg eq z
  refine ⟨s,ds,?_⟩
  have q := variation_bound (r:=r) (f:=f) (k:=k) (F:=F) u n
  have l : 0≤loss a g h := by unfold loss; positivity
  exact le_of_sub_nonpos (by
    linarith only [bd,q,l,mul_le_mul_of_nonneg_right v
      (by unfold density; positivity : 0 ≤ density a r f)])

end

/-! ## Weighted energy on a whole closed arclength slice -/

section

/-- One arclength slice. The weight is a², with spatial derivatives i,j,
normal derivative N and margin e. U is the height variation with tangential
transport removed. Only V=h−A, the combined flux, needs to be differentiated. -/
structure SectionData where
  a : ℝ → ℝ
  e : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  N : ℝ → ℝ
  r : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  U : ℝ → ℝ
  Us : ℝ → ℝ
  k : ℝ → ℝ
  F : ℝ → ℝ

namespace SectionData
variable (s : SectionData)

def W (x : ℝ) := s.a x ^ 2
def V (x : ℝ) := s.h x - s.A x
def measureE (x : ℝ) := density (s.a x) (s.r x) (s.f x)
def measureEs (x : ℝ) := slopeDensity (s.a x) (s.i x) (s.r x) (s.f x) (s.g x)
def spatialFlux (m x : ℝ) :=
  potential m (s.W x) (s.i x) (s.r x) (s.f x) (s.g x) (s.U x) (s.V x)
def evolution (x : ℝ) :=
  action (s.a x) (s.r x) (s.f x) (s.U x) (s.Us x) +
    variation (s.a x) (s.N x) (s.r x) (s.f x) (s.k x) (s.F x)
def remainder (m L b x : ℝ) :=
  edge m L (s.e x) (s.r x) (s.f x) (s.g x) +
    |s.F x| * b*s.e x^2*(s.r x^2+s.f x^2)

structure Regular : Prop where
  dw : ∀ x, HasDerivAt s.W (s.i x) x
  di : ∀ x, HasDerivAt s.i (s.j x) x
  dr : ∀ x, HasDerivAt s.r (s.f x) x
  df : ∀ x, HasDerivAt s.f (s.g x) x
  dg : ∀ x, HasDerivAt s.g (s.h x) x
  du : ∀ x, HasDerivAt s.U (s.Us x) x
  dv : ∀ x, HasDerivAt s.V (s.B x-s.U x) x
  ca : Continuous s.a
  ce : Continuous s.e
  cn : Continuous s.N
  ck : Continuous s.k
  cF : Continuous s.F
  cus : Continuous s.Us

/-- Where the cutoff and its derivatives vanish, no curvature scale or graph
error bound is required. -/
def Controlled (m b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  (s.a x=0 ∧ s.i x=0 ∧ s.j x=0 ∧ s.N x=0 ∧ s.e x=0) ∨
    (Local (s.a x) (s.e x) (s.i x) (s.j x) m (s.f x) (s.g x) (s.A x) (s.B x) ∧
      |s.N x| ≤ b*s.a x*(s.a x+s.e x) ∧ |s.F x| * (|s.k x| + b) ≤ v x)

end SectionData

end

/-! ## Regularity and the pointwise balance at the edge of the cutoff -/

section
namespace SectionData
variable {s : SectionData} {m b L l x : ℝ} {v : ℝ → ℝ}
namespace Regular
variable (d : s.Regular)
include d

theorem cr : Continuous s.r := continuous_iff_continuousAt.mpr fun x => (d.dr x).continuousAt
theorem cf : Continuous s.f := continuous_iff_continuousAt.mpr fun x => (d.df x).continuousAt
theorem cg : Continuous s.g := continuous_iff_continuousAt.mpr fun x => (d.dg x).continuousAt
theorem ci : Continuous s.i := continuous_iff_continuousAt.mpr fun x => (d.di x).continuousAt
theorem cu : Continuous s.U := continuous_iff_continuousAt.mpr fun x => (d.du x).continuousAt

theorem continuousE : Continuous s.measureE :=
  (d.ca.pow 2).mul ((d.cr.pow 2).add (d.cf.pow 2))

theorem slopeE : Continuous s.measureEs :=
  (d.ci.mul ((d.cr.pow 2).add (d.cf.pow 2))).add
    ((((d.ca.pow 2).const_mul 2).mul d.cf).mul (d.cr.add d.cg))

theorem derivative (x : ℝ) : HasDerivAt s.measureE (s.measureEs x) x := by
  apply ((d.dw x).mul (((d.dr x).pow 2).add ((d.df x).pow 2))).congr_deriv
  simp only [measureEs,slopeDensity,Pi.add_apply,Pi.pow_apply,W]
  ring

theorem variation : Continuous s.evolution := by
  have a := d.ca
  have b := d.cn
  have c := d.ck
  have e := d.cF
  have f := d.cr
  have g := d.cf
  have u := d.cu
  have j := d.cus
  unfold evolution action RelativeGraph.variation
  fun_prop

theorem margin (m L b : ℝ) : Continuous (s.remainder m L b) := by
  have a := d.ce
  have e := d.cF
  have f := d.cr
  have g := d.cf
  have h := d.cg
  unfold remainder edge
  fun_prop

theorem off (m : ℝ) (a : s.a x=0) (i : s.i x=0) (j : s.j x=0) :
    HasDerivAt (s.spatialFlux m) 0 x := by
  have r := ((((d.dw x).const_mul (1+80*m^2)).mul (d.df x)).mul (d.dg x)).add
    (((d.dw x).mul (d.df x)).mul (d.du x))
  have c := (((d.dw x).mul ((d.dr x).sub (d.dg x))).sub ((d.di x).mul (d.df x))).mul (d.dv x)
  apply (r.sub c).congr_deriv
  simp [W,a,i,j]

theorem on_arc (c : s.Controlled m b v x) (p : 0≤L) (u : 0≤b) :
    ∃ y, HasDerivAt (s.spatialFlux m) y x ∧
      s.evolution x + L*(s.measureE x+|s.measureEs x|) ≤
        y + cost m L*s.measureE x + s.remainder m L b x + v x*s.measureE x := by
  rcases c with ⟨a,i,j,n,e⟩|⟨w,h,z⟩
  · refine ⟨0,d.off m a i j,?_⟩
    simp [evolution,action,RelativeGraph.variation,measureE,measureEs,density,slopeDensity,
      remainder,edge,a,i,n,e]
  exact integrand w p (d.dw x) (d.di x) (d.dr x) (d.df x) (d.dg x) (d.du x)
    (d.dv x) rfl rfl rfl rfl rfl (by ring) rfl u h z

end Regular
end SectionData

end

/-! ## Energy and pointwise comparison on a full period -/

section
namespace SectionData
variable {s : SectionData} {m b L l x : ℝ} {v : ℝ → ℝ}
namespace Regular
variable (d : s.Regular)
include d

theorem integrated (h : 1≤l) (p : 0≤b) (a : Continuous v) (w : ∀ x∈Icc 0 l, 0≤v x)
    (z : (∫ x in (0:ℝ)..l, v x) ≤ L)
    (e : s.spatialFlux m l = s.spatialFlux m 0) (k : ∀ x∈Icc 0 l, s.Controlled m b v x) :
    (∫ x in (0:ℝ)..l, s.evolution x) ≤ cost m L*(∫ x in (0:ℝ)..l, s.measureE x) +
      ∫ x in (0:ℝ)..l, s.remainder m L b x := by
  have r := (intervalIntegral.integral_nonneg (zero_le_one.trans h) w).trans z
  exact period_estimate h e d.continuousE (fun _ _ => by unfold measureE density; positivity)
    (fun x _ => d.derivative x) d.slopeE d.variation (d.margin m L b) a w z
    (fun x u => d.on_arc (k x u) r p)

theorem at_center (h : 1≤l) (p : x∈Icc 0 l) (a : s.a x=1)
    (k : ∀ x∈Icc 0 l, s.Controlled m b v x) :
    s.r x^2 ≤ 4*(∫ y in (0:ℝ)..l, s.measureE y) +
      ∫ y in (0:ℝ)..l, s.e y^2*s.r y^2 := by
  apply observed (W:=s.W) (E:=fun y => s.e y^2) h p (by simp [W,a])
    d.dw d.dr d.ci d.cf (d.ce.pow 2) (fun y _ => sq_nonneg _)
  intro y e
  rcases k y e with ⟨_,j,_,_,_⟩|⟨w,_,_⟩
  · rw [j,abs_zero,W]
    positivity
  unfold W
  exact w.unit.trans (by nlinarith [sq_nonneg (s.a y - s.e y),sq_nonneg (s.a y),sq_nonneg (s.e y)])

end Regular
end SectionData

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.motion_identity
#print axioms MigrationGeometry.Carrier.RelativeGraph.variation_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.integrand
#print axioms MigrationGeometry.Carrier.RelativeGraph.SectionData.Regular.derivative
#print axioms MigrationGeometry.Carrier.RelativeGraph.SectionData.Regular.off
#print axioms MigrationGeometry.Carrier.RelativeGraph.SectionData.Regular.on_arc
#print axioms MigrationGeometry.Carrier.RelativeGraph.SectionData.Regular.integrated
#print axioms MigrationGeometry.Carrier.RelativeGraph.SectionData.Regular.at_center
