import PhaseHullFlow.BranchIntegral

/-! # Elimination of the spatial derivatives of the elastic force -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

/-- Scaled spatial derivative of the projected test coefficient. -/
def kernel (c : ℝ) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  deriv F (J.X x)*J.T x*mark c (S.u x) (S.p x)

def kernel1 (c : ℝ) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  ε*deriv (deriv F) (J.X x)*J.T x^2*mark c (S.u x) (S.p x)+
  deriv F (J.X x)*(S.u x*J.N x*mark c (S.u x) (S.p x)+J.T x*markU c (S.u x) (S.p x)*S.p x)

theorem smooth_d (i : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp i).2

theorem pull_deriv (i : ContDiff ℝ ∞ F) (J : S.Component) (x : ℝ) :
    HasDerivAt (fun x => F (J.X x)) (deriv F (J.X x)*(S.ρ x*J.T x)) x :=
  ((i.differentiable (by simp) _).hasDerivAt.comp _ (J.dx x))

theorem kernel_deriv (h : S.Bounds c K) (J : S.Component) (i : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (kernel c F J) (S.ρ x/ε * kernel1 c F J x) x := by
  have a := mark_chain h.positive (h.stress x) (S.du x) S.cp.continuousAt
  apply (((pull_deriv (smooth_d i) J x).fun_mul (J.dt x)).fun_mul a).congr_deriv
  have u := S.high
  simp only [kernel1]
  field_simp
  ring
end Detector

end

/-! ## The only term with two factors of the force -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def single (c : ℝ) (F : ℝ → ℝ) (ε u p T N X : ℝ) :=
  ε^2*deriv (deriv (deriv F)) X*T^3*mark c u p+
  ε*deriv (deriv F) X*T*(3*u*N*mark c u p+2*T*markU c u p*p)+
  deriv F X*(2*u*N*markU c u p*p+T*(markUU c u p*p^2-markU c u p*u^3/2))

def double (c : ℝ) (F : ℝ → ℝ) (u p T X : ℝ) :=
  deriv F X*T*markU c u p

def kernel2 (c : ℝ) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  single c F ε (S.u x) (S.p x) (J.T x) (J.N x) (J.X x)+
  ε*S.f x*double c F (S.u x) (S.p x) (J.T x) (J.X x)+
  deriv F (J.X x)*mark c (S.u x) (S.p x)*(S.p x*J.N x-S.u x^2*J.T x)

theorem kernel1_deriv (h : S.Bounds c K) (J : S.Component) (i : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (kernel1 c F J) (S.ρ x/ε * kernel2 c F J x) x := by
  have a := mark_chain h.positive (h.stress x) (S.du x) S.cp.continuousAt
  have b := markU_chain h.positive (h.stress x) (S.du x) S.cp.continuousAt
  have q := pull_deriv (smooth_d i) J x
  have w := pull_deriv (smooth_d (smooth_d i)) J x
  apply (((((w.const_mul ε).fun_mul ((J.dt x).fun_pow 2)).fun_mul a)).fun_add
    (q.fun_mul ((((S.du x).fun_mul (J.dn x)).fun_mul a).fun_add
      (((J.dt x).fun_mul b).fun_mul (S.dp x))))).congr_deriv
  have r := S.high
  norm_num [kernel2,single,double,bend]
  field_simp
  ring
end Detector

end

/-! ## Scaled material rates and the derivative of the marked density -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

structure Rates (S : Sample P ε) (L G : ℝ → ℝ) : Prop where
  dl : Differentiable ℝ L
  pl : L P=L 0
  pg : G P=G 0
  df : ∀ x,HasDerivAt S.f (S.ρ x/ε*G x) x
  dg : ∀ x,HasDerivAt G (S.ρ x/ε*(-L x-S.u x^2*S.f x)) x
  current : ∀ x,S.F x=S.p x*S.f x-S.u x*G x

def rawJ (c : ℝ) (F L : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  deriv F (J.X x)*(-S.f x*J.N x)*mark c (S.u x) (S.p x)*(S.ρ x*S.p x)+
  F (J.X x)*markU c (S.u x) (S.p x)*(L x/ε)*(S.ρ x*S.p x)+
  F (J.X x)*mark c (S.u x) (S.p x)*deriv L x

def netJ (c : ℝ) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  S.f x*(single c F ε (S.u x) (S.p x) (J.T x) (J.N x) (J.X x)+
    ε*S.f x*double c F (S.u x) (S.p x) (J.T x) (J.X x))

def fluxJ (c : ℝ) (F L G : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  F (J.X x)*mark c (S.u x) (S.p x)*L x+
    ε*(kernel c F J x*G x-kernel1 c F J x*S.f x)

theorem seam {f : ℝ → ℝ} (m : Function.Periodic f P) : f P=f 0 := by
  simpa only [zero_add] using m 0

theorem fluxJ_seam (j : Rates S l g) (J : S.Component) (c : ℝ) (F) :
    fluxJ c F l g J P=fluxJ c F l g J 0 := by
  unfold fluxJ kernel kernel1
  rw [seam J.bx,seam J.bt,seam J.bn,seam S.pu,seam S.pp,seam S.pf,j.pl,j.pg]

theorem fluxJ_slope (h : S.Bounds c K) (j : Rates S l g) (J : S.Component)
    (i : ContDiff ℝ ∞ F) (x : ℝ) : HasDerivAt (fluxJ c F l g J)
    (rawJ c F l J x-S.ρ x*netJ c F J x) x := by
  have a := mark_chain h.positive (h.stress x) (S.du x) S.cp.continuousAt
  have b := ((pull_deriv i J x).fun_mul a).fun_mul (j.dl x).hasDerivAt
  have u := (kernel_deriv h J i x).fun_mul (j.dg x)
  have v := (kernel1_deriv h J i x).fun_mul (j.df x)
  apply (b.fun_add ((u.fun_sub v).const_mul ε)).congr_deriv
  have r := S.high
  simp only [rawJ,netJ,kernel2,kernel]
  field_simp
  ring
end Detector

end

/-! ## Removing spatial derivatives of the force in the local energy -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

namespace Detector

def coeffE (F : ℝ → ℝ) (ε u p T N X : ℝ) :=
  ε*u*F X-deriv F X*(N*(u^2/2+ε^2)+2*T*p+u^2*N)-ε*deriv (deriv F) X*T^2*u

def rawE (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  deriv F (J.X x)*(-S.f x*J.N x)*(S.ρ x*S.mu x)+
  F (J.X x)*(deriv S.F x-S.ρ x*(S.f x^2-ε*S.u x*S.f x))

def netE (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  S.f x*coeffE F ε (S.u x) (S.p x) (J.T x) (J.N x) (J.X x)-F (J.X x)*S.f x^2

def fluxE (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  F (J.X x)*S.F x+ε*(deriv F (J.X x)*J.T x*S.u x*S.f x)

theorem fluxE_seam (J : S.Component) (F) : fluxE F J P=fluxE F J 0 := by
  unfold fluxE
  rw [seam J.bx,seam J.bt,seam S.pu,seam S.pf,seam S.pF]

theorem fluxE_slope (j : Rates S l g) (J : S.Component)
    (i : ContDiff ℝ ∞ F) (x : ℝ) : HasDerivAt (fluxE F J) (rawE F J x-S.ρ x*netE F J x) x := by
  have d : DifferentiableAt ℝ S.F x := by
    rw [funext j.current]
    exact (((S.dp x).fun_mul (j.df x)).fun_sub ((S.du x).fun_mul (j.dg x))).differentiableAt
  have b := (pull_deriv i J x).fun_mul d.hasDerivAt
  have v := (((pull_deriv (smooth_d i) J x).fun_mul (J.dt x)).fun_mul (S.du x)).fun_mul (j.df x)
  apply (b.fun_add (v.const_mul ε)).congr_deriv
  have r := S.high
  simp only [rawE,netE,coeffE,j.current,Sample.mu,bend]
  field_simp
  ring
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.kernel_deriv
#print axioms MigrationGeometry.PhaseHulls.Detector.kernel1_deriv
#print axioms MigrationGeometry.PhaseHulls.Detector.fluxJ_slope
#print axioms MigrationGeometry.PhaseHulls.Detector.fluxE_slope
