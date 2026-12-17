import Migration.Stress.Material
import Migration.Stress.Loop

/-! Position equation, equal-speed compatibility and curvature evolution. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- A moving arclength chart. The geometric curve at fixed parameter
q is γ(t,qL(t)). The fields kt and spin record regularity in time,
without prescribing the values of either velocity. -/
structure Motion where
  p : ℝ → Jet
  γ : ℝ → ℝ → ℂ
  base : ℝ → ℂ
  L : ℝ → ℝ
  Lt : ℝ → ℝ
  v : ℝ → ℝ → ℝ
  vs : ℝ → ℝ → ℝ
  Fs : ℝ → ℝ → ℝ
  Fss : ℝ → ℝ → ℝ
  kt : ℝ → ℝ → ℝ
  spin : ℝ → ℝ → ℝ

namespace Motion
variable (m : Motion)
def K (t s : ℝ) := (m.p t).k s
def Ks (t s : ℝ) := (m.p t).dk s
def F (t s : ℝ) := (m.p t).F s
def T (t s : ℝ) := m.base t * (m.p t).T s
def N (t s : ℝ) := Complex.I * m.T t s
def vel (t s : ℝ) := (m.v t s:ℂ)*m.T t s - (m.F t s:ℂ)*m.N t s
def turn (t s : ℝ) := (m.spin t s:ℂ)*m.N t s

theorem T_s (t s : ℝ) : HasDerivAt (m.T t) ((m.K t s:ℂ)*m.N t s) s := by
  apply (((m.p t).T_deriv s).const_mul (m.base t)).congr_deriv
  unfold N T K Jet.N
  ring

theorem N_s (t s : ℝ) : HasDerivAt (m.N t) (-(m.K t s:ℂ)*m.T t s) s := by
  apply ((m.T_s t s).const_mul Complex.I).congr_deriv
  unfold N
  linear_combination ((m.K t s:ℂ)*m.T t s) * Complex.I_sq

end Motion

/-- Smooth equal-speed planar free flow on a finite interval. Time
derivatives are required only in the interior. Jointly continuous fields
on this interval may be extended constantly beyond both time endpoints.
The tangential speed is not fixed. There are no assumed energy identities. -/
structure Flow (m : Motion) (S : ℝ) : Prop where
  dur : 0 < S
  pos : ∀ t ∈ Icc 0 S, 0 < m.L t
  unit : ∀ t ∈ Icc 0 S, ‖m.base t‖ = 1
  closed : ∀ t ∈ Icc 0 S, Function.Periodic (m.γ t) (m.L t)
  pk : ∀ t ∈ Icc 0 S, Function.Periodic (m.K t) (m.L t)
  pv : ∀ t ∈ Icc 0 S, Function.Periodic (m.v t) (m.L t)
  cx : Joint m.γ
  cT : Joint m.T
  ck : Joint m.K
  cF : Joint m.F
  cv : Joint m.v
  cL : Continuous m.L
  cLt : Continuous m.Lt
  ckt : Joint m.kt
  cspin : Joint m.spin
  cFss : ∀ t ∈ Icc 0 S, Continuous (m.Fss t)
  dx : ∀ t ∈ Icc 0 S, ∀ s, HasDerivAt (m.γ t) (m.T t s) s
  dv : ∀ t ∈ Icc 0 S, ∀ s, HasDerivAt (m.v t) (m.vs t s) s
  df : ∀ t ∈ Icc 0 S, ∀ s, HasDerivAt (m.F t) (m.Fs t s) s
  df' : ∀ t ∈ Icc 0 S, ∀ s, HasDerivAt (m.Fs t) (m.Fss t s) s
  dl : ∀ t ∈ Ioo 0 S, HasDerivAt m.L (m.Lt t) t
  dT : ∀ t ∈ Ioo 0 S, ∀ q,
    HasDerivAt (fun u => mat m.L m.T u q) (mat m.L m.turn t q) t
  dK : ∀ t ∈ Ioo 0 S, ∀ q,
    HasDerivAt (fun u => mat m.L m.K u q) (mat m.L m.kt t q) t
  free : ∀ t ∈ Ioo 0 S, ∀ q,
    HasDerivAt (fun u => mat m.L m.γ u q) (mat m.L m.vel t q) t

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem base_ne {t : ℝ} (ht : t ∈ Icc 0 S) : m.base t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.unit t ht]; norm_num)

theorem T_unit {t : ℝ} (ht : t ∈ Icc 0 S) (s : ℝ) : ‖m.T t s‖ = 1 := by
  rw [Motion.T,norm_mul,h.unit t ht,(m.p t).T_unit,mul_one]

theorem N_unit {t : ℝ} (ht : t ∈ Icc 0 S) (s : ℝ) : ‖m.N t s‖ = 1 := by
  rw [Motion.N,norm_mul,Complex.norm_I,h.T_unit ht,one_mul]

theorem cN : Joint m.N := continuous_const.mul h.cT
theorem pT {t : ℝ} (ht : t ∈ Icc 0 S) : Function.Periodic (m.T t) (m.L t) := by
  intro s
  have d := HasDerivAt.comp_add_const s (m.L t) (h.dx t ht (s+m.L t))
  rw [show (fun x => m.γ t (x+m.L t)) = m.γ t from funext (h.closed t ht)] at d
  exact d.unique (h.dx t ht s)

theorem loop {t : ℝ} (ht : t ∈ Icc 0 S) : Loop (m.p t) (m.L t) := by
  refine ⟨h.pos t ht,h.pk t ht,?_,?_⟩
  · have e := h.pT ht 0
    rw [zero_add] at e
    exact mul_left_cancel₀ (h.base_ne ht) e
  · have ct : Continuous (m.T t) := h.cT.comp (continuous_const.prodMk continuous_id)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=m.L t)
      (fun s _ => h.dx t ht s) (ct.intervalIntegrable ..)
    have cl : m.γ t (m.L t) = m.γ t 0 := by simpa using h.closed t ht 0
    unfold Motion.T at e
    rw [cl,sub_self,intervalIntegral.integral_const_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (h.base_ne ht)

end Flow

end

section

open Real MeasureTheory
open scoped Interval

theorem chain_q {f : ℝ → ℂ} {q l : ℝ} {d : ℂ} (h : HasDerivAt f d (q*l)) :
    HasDerivAt (fun r => f (r*l)) ((l:ℂ)*d) q := by
  have a : HasDerivAt (fun r => r*l) l q := by
    simpa using ((hasDerivAt_id' q).mul_const l)
  rw [← Complex.real_smul]
  exact h.scomp q a

/-- Exchange derivatives in a uniformly rescaled moving chart. -/
theorem commute {L Lt : ℝ → ℝ} {S t s : ℝ}
    (ht : t ∈ Ioo 0 S) (lp : 0 < L t) (cl : Continuous L) (cd : Continuous Lt)
    (dl : ∀ u ∈ Ioo 0 S, HasDerivAt L (Lt u) u)
    {x y v z : ℝ → ℝ → ℂ} (cy : Joint y) (cz : Joint z)
    (dx : ∀ u ∈ Ioo 0 S, ∀ r, HasDerivAt (x u) (y u r) r)
    (xt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => mat L x r q) (mat L v u q) u)
    (yt : ∀ u ∈ Ioo 0 S, ∀ q, HasDerivAt (fun r => mat L y r q) (mat L z u q) u)
    {d : ℂ} (vs : HasDerivAt (v t) d s) :
    (L t:ℂ)*d = (Lt t:ℂ)*y t s + (L t:ℂ)*z t s := by
  let Y := fun u q => (L u:ℂ)*mat L y u q
  let Z := fun u q => (Lt u:ℂ)*mat L y u q + (L u:ℂ)*mat L z u q
  have cc := Complex.continuous_ofReal.comp (cl.comp (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1)))
  have dd := Complex.continuous_ofReal.comp (cd.comp (continuous_fst : Continuous (fun z : ℝ × ℝ => z.1)))
  have c1 : Joint Y := cc.mul (joint_mat cl cy)
  have c2 : Joint Z := (dd.mul (joint_mat cl cy)).add (cc.mul (joint_mat cl cz))
  have dq (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (mat L x u) (Y u q) q := chain_q (dx u hu (q*L u))
  have dt (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (fun r => Y r q) (Z u q) u := by
    apply ((dl u hu).ofReal_comp.mul (yt u hu q)).congr_deriv
    dsimp [Z]
  let q := s/L t
  have e : q*L t=s := div_mul_cancel₀ _ lp.ne'
  have a := mixed_partial ht c1 c2 dq xt dt q
  have b : HasDerivAt (mat L v t) ((L t:ℂ)*d) q := chain_q (by rwa [e] : HasDerivAt (v t) d (q*L t))
  have r := b.unique a
  dsimp only [Z,mat] at r
  rwa [e] at r

end

section

open Real MeasureTheory
open scoped Interval

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem frame_ident {t s : ℝ} (ht : t ∈ Icc 0 S) {x y z w : ℝ}
    (e : (x:ℂ)*m.T t s+(y:ℂ)*m.N t s=(z:ℂ)*m.T t s+(w:ℂ)*m.N t s) :
    x = z ∧ y = w := by
  have p : m.T t s ≠ 0 := norm_ne_zero_iff.mp (by rw [h.T_unit ht]; norm_num)
  have b : (x:ℂ)+(y:ℂ)*Complex.I = (z:ℂ)+(w:ℂ)*Complex.I := by
    apply mul_right_cancel₀ p
    unfold Motion.N at e
    rw [add_mul,add_mul,mul_assoc (y:ℂ),mul_assoc (w:ℂ)]
    exact e
  constructor
  · simpa using congrArg Complex.re b
  · simpa using congrArg Complex.im b

theorem velocity_s {t : ℝ} (ht : t ∈ Icc 0 S) (s : ℝ) :
    HasDerivAt (m.vel t)
      (((m.vs t s+m.F t s*m.K t s:ℝ):ℂ)*m.T t s +
       ((-m.Fs t s+m.v t s*m.K t s:ℝ):ℂ)*m.N t s) s := by
  apply (((h.dv t ht s).ofReal_comp.mul (m.T_s t s)).sub
    ((h.df t ht s).ofReal_comp.mul (m.N_s t s))).congr_deriv
  push_cast
  ring

/-- The length-element law and angular velocity follow from the position
equation and the arclength chart. -/
theorem first_law {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.L t*(m.vs t s+m.F t s*m.K t s) = m.Lt t ∧
      m.spin t s = -m.Fs t s+m.v t s*m.K t s := by
  have z := Ioo_subset_Icc_self ht
  have cc : Joint m.turn := (Complex.continuous_ofReal.comp h.cspin).mul h.cN
  have q := commute ht (h.pos t z) h.cL h.cLt h.dl h.cT cc
    (fun r hr => h.dx r (Ioo_subset_Icc_self hr)) h.free h.dT (h.velocity_s z s)
  have e : m.L t*(m.vs t s+m.F t s*m.K t s) = m.Lt t ∧
      m.L t*(-m.Fs t s+m.v t s*m.K t s) = m.L t*m.spin t s := by
    apply h.frame_ident (s:=s) z
    unfold Motion.turn at q
    push_cast at q ⊢
    linear_combination q
  exact ⟨e.1,(mul_left_cancel₀ (h.pos t z).ne' e.2).symm⟩

theorem spin_s {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    HasDerivAt (m.spin t) (-m.Fss t s+m.vs t s*m.K t s+m.v t s*m.Ks t s) s := by
  have z := Ioo_subset_Icc_self ht
  have e : m.spin t = fun r => -m.Fs t r+m.v t r*m.K t r := funext fun r => (h.first_law ht r).2
  rw [e]
  apply ((h.df' t z s).neg.add ((h.dv t z s).mul ((m.p t).d0 s))).congr_deriv
  unfold Motion.K Motion.Ks
  ring

end Flow

end

section

open Real MeasureTheory
open scoped Interval

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem normal_t {t : ℝ} (ht : t ∈ Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => mat m.L m.N u q)
      (-((mat m.L m.spin t q:ℝ):ℂ)*mat m.L m.T t q) t := by
  apply ((h.dT t ht q).const_mul Complex.I).congr_deriv
  unfold mat Motion.turn Motion.N
  linear_combination ((m.spin t (q*m.L t):ℂ)*m.T t (q*m.L t))*Complex.I_sq

theorem turn_s {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    HasDerivAt (m.turn t)
      (((-m.spin t s*m.K t s:ℝ):ℂ)*m.T t s +
      ((-m.Fss t s+m.vs t s*m.K t s+m.v t s*m.Ks t s:ℝ):ℂ)*m.N t s) s := by
  apply ((h.spin_s ht s).ofReal_comp.mul (m.N_s t s)).congr_deriv
  push_cast
  ring

theorem compatibility {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.L t*(-m.Fss t s+m.vs t s*m.K t s+m.v t s*m.Ks t s) =
      m.Lt t*m.K t s + m.L t*m.kt t s := by
  let y := fun u r => (m.K u r:ℂ)*m.N u r
  let z := fun u r => (m.kt u r:ℂ)*m.N u r -
      (m.K u r:ℂ)*(m.spin u r:ℂ)*m.T u r
  have cy : Joint y := (Complex.continuous_ofReal.comp h.ck).mul h.cN
  have cz : Joint z := ((Complex.continuous_ofReal.comp h.ckt).mul h.cN).sub
    (((Complex.continuous_ofReal.comp h.ck).mul (Complex.continuous_ofReal.comp h.cspin)).mul h.cT)
  have d (u : ℝ) (hu : u ∈ Ioo 0 S) (q : ℝ) :
      HasDerivAt (fun r => mat m.L y r q) (mat m.L z u q) u := by
    apply ((h.dK u hu q).ofReal_comp.mul (h.normal_t hu q)).congr_deriv
    dsimp [mat,z]
    ring
  have it := Ioo_subset_Icc_self ht
  have e := commute ht (h.pos t it) h.cL h.cLt h.dl cy cz
    (fun u _ => m.T_s u) h.dT d (h.turn_s ht s)
  have a : m.L t*(-m.spin t s*m.K t s) = -m.L t*m.K t s*m.spin t s ∧
      m.L t*(-m.Fss t s+m.vs t s*m.K t s+m.v t s*m.Ks t s) =
      m.Lt t*m.K t s + m.L t*m.kt t s := by
    apply h.frame_ident (s:=s) it
    dsimp only [y,z] at e
    push_cast at e ⊢
    linear_combination e
  exact a.2

/-- The signed curvature equation including tangential transport. -/
theorem curvature_t {t : ℝ} (ht : t ∈ Ioo 0 S) (s : ℝ) :
    m.kt t s = -m.Fss t s - (m.K t s)^2*m.F t s + m.v t s*m.Ks t s := by
  apply mul_left_cancel₀ (h.pos t (Ioo_subset_Icc_self ht)).ne'
  linarith only [h.compatibility ht s,congrArg (fun b => b*m.K t s) (h.first_law ht s).1]

end Flow

end

end MigrationGeometry.Stress
