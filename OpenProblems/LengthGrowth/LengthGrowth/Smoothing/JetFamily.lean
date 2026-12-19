import LengthGrowth.Smoothing.BarrierControl

/-! # Arclength profiles and time-dependent comparison families -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


/-- Each member is periodic to all orders. No continuity of the phase
or of the reference in the time variable is required. -/
structure Family where
  f : ℝ → ℕ → ℝ → ℝ
  d : ∀ t i x, HasDerivAt (f t i) (f t (i+1) x) x
  ends : ∀ t i,f t i 1=f t i 0

namespace Family
variable (u v : Family)

def energy (i : ℕ) (t : ℝ) := ∫ x in (0:ℝ)..1,u.f t i x^2

def Controlled : Prop :=
  ∀ i : ℕ, ∃ M : ℝ,∀ᶠ t in atTop,u.energy i t ≤ M

def diff : Family where
  f t i := u.f t i-v.f t i
  d t i x := (u.d t i x).sub (v.d t i x)
  ends t i := by rw [Pi.sub_apply,Pi.sub_apply,u.ends,v.ends]

def ofCurve (c : ForwardImmersion) : Family where
  f t := K (slice c t)
  d t := K_d (slice c t)
  ends t := K_ends (slice c t)

theorem curve_controlled (c : ForwardImmersion) (hf : c.IsNormalFEF)
    {B : ℝ} (cap : ∀ᶠ t in atTop,2*c.normalizedProduct t≤B) :
    (ofCurve c).Controlled := by
  obtain ⟨a,_,h⟩ := bounded c hf cap
  intro i
  obtain ⟨M,_,b⟩ := h i
  exact ⟨M,eventually_atTop.mpr ⟨a,b⟩⟩

theorem c (t : ℝ) (i : ℕ) : Continuous (u.f t i) :=
  continuous_iff_continuousAt.mpr (fun x => (u.d t i x).continuousAt)

theorem it (t : ℝ) (i : ℕ) : iteratedDeriv i (u.f t 0)=u.f t i := by
  induction i with
  | zero => exact iteratedDeriv_zero
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun x => (u.d t i x).deriv)

theorem nn (i : ℕ) (t : ℝ) : 0≤u.energy i t :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)

theorem diff_sq (i : ℕ) (t : ℝ) :
    (u.diff v).energy i t ≤ 2*u.energy i t+2*v.energy i t := by
  have a := u.c t i
  have b := v.c t i
  have p : Continuous (fun x => 2*u.f t i x^2) := by fun_prop
  have q : Continuous (fun x => 2*v.f t i x^2) := by fun_prop
  have k := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (f:=fun x => (u.f t i x-v.f t i x)^2) (g:=fun x => 2*u.f t i x^2+2*v.f t i x^2)
    zero_le_one (by apply Continuous.intervalIntegrable;fun_prop)
    ((p.add q).intervalIntegrable ..) (by
      intro x _
      nlinarith only [sq_nonneg (u.f t i x+v.f t i x)])
  rw [intervalIntegral.integral_add (p.intervalIntegrable ..) (q.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at k
  exact k

theorem diff_controlled (a : u.Controlled) (b : v.Controlled) : (u.diff v).Controlled := by
  intro i
  obtain ⟨M,m⟩ := a i
  obtain ⟨N,n⟩ := b i
  refine ⟨2*M+2*N,?_⟩
  filter_upwards [m,n] with t hm hn
  linarith only [u.diff_sq v i t,hm,hn]

theorem convex (i : ℕ) (t : ℝ) :
    u.energy (i+1) t^2 ≤ u.energy i t*u.energy (i+2) t := by
  have b := interval_integral_mul_sq_le (u.c t i) (u.c t (i+2)) (a:=0) (b:=1) zero_le_one
  rw [periodic_ibp (u.d t i) (u.d t (i+1)) (u.c t _) (u.c t _) (u.ends t _) (u.ends t _),neg_sq] at b
  simpa only [energy,sq] using b

end Family

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Family.diff_controlled
#print axioms LengthGrowth.Smoothing.Family.curve_controlled
