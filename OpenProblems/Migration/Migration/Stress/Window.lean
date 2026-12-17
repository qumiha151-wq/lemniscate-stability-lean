import Migration.Stress.Closed

/-! Observation windows, local curvature and distant contributions. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- Values of a distance weight and its first two arclength derivatives,
together with its normal derivative, on a single time slice. -/
structure Window where
  u : ℝ → ℝ
  du : ℝ → ℝ
  ddu : ℝ → ℝ
  η : ℝ → ℝ

namespace Window
variable (w : Window)

def W (s : ℝ) := w.u s^3
def dW (s : ℝ) := 3*w.u s^2*w.du s
def ddW (s : ℝ) := 6*w.u s*w.du s^2 + 3*w.u s^2*w.ddu s
def nW (s : ℝ) := 3*w.u s^2*w.η s
def Q (s : ℝ) := max (w.u s-1/2) 0
def φ (s : ℝ) := w.Q s^2
def nφ (s : ℝ) := 2*w.Q s*w.η s

def P (p : Jet) (L : ℝ) := (∫ s in (0:ℝ)..L, w.W s * p.k s^2)/2
def Z (p : Jet) (L : ℝ) := ∫ s in (0:ℝ)..L, w.W s * p.F s^2
def J (L : ℝ) := ∫ s in (0:ℝ)..L, w.φ s
def Y (p : Jet) (L a : ℝ) := w.P p L + a^2*w.J L

end Window

/-- The geometric hypotheses used by the localization argument. -/
structure Valid (p : Jet) (w : Window) (L a : ℝ) : Prop extends Loop p L where
  scale : 0 < a
  pu : Function.Periodic w.u L
  d0 : ∀ s, HasDerivAt w.u (w.du s) s
  d1 : ∀ s, HasDerivAt w.du (w.ddu s) s
  c2 : Continuous w.ddu
  cn : Continuous w.η
  unit : ∀ s, w.u s ∈ Ioc 0 1
  ds : ∀ s, |w.du s| ≤ a*w.u s^2
  dn : ∀ s, |w.η s| ≤ a*w.u s^2
  dss : ∀ s, |w.ddu s| ≤ 4*a^2*w.u s^3 + a*w.u s^2*|p.k s|

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem cu : Continuous w.u := continuous_iff_continuousAt.mpr fun s => (h.d0 s).continuousAt
theorem cdu : Continuous w.du := continuous_iff_continuousAt.mpr fun s => (h.d1 s).continuousAt
theorem pdu : Function.Periodic w.du L := periodic_derivative h.pu h.d0
theorem cW : Continuous w.W := h.cu.pow 3
theorem cQ : Continuous w.Q := (h.cu.sub continuous_const).max continuous_const
theorem cφ : Continuous w.φ := h.cQ.pow 2

theorem u_pos (s : ℝ) : 0 < w.u s := (h.unit s).1
theorem W_pos (s : ℝ) : 0 < w.W s := pow_pos (h.u_pos _) _
theorem P_nn : 0 ≤ w.P p L :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall h.pos.le
    (fun s => mul_nonneg (h.W_pos s).le (sq_nonneg _))) (by norm_num)

theorem Z_nn : 0 ≤ w.Z p L :=
  intervalIntegral.integral_nonneg_of_forall h.pos.le
    (fun s => mul_nonneg (h.W_pos s).le (sq_nonneg _))

theorem J_nn : 0 ≤ w.J L :=
  intervalIntegral.integral_nonneg_of_forall h.pos.le (fun s => sq_nonneg (w.Q s))

theorem Y_nn : 0 ≤ w.Y p L a := add_nonneg h.P_nn (mul_nonneg (sq_nonneg _) h.J_nn)

/-- The weight cannot halve before one local length scale. -/
theorem stays {s t : ℝ} (hs : s ≤ t) :
    (1+a*(t-s)*w.u s)*w.u t ≥ w.u s := by
  have ps := h.u_pos s
  have pt := h.u_pos t
  rcases hs.eq_or_lt with eq | hs
  · simp [eq]
  let f := fun x => (w.u x)⁻¹
  let g := fun x => -(w.du x) / (w.u x)^2
  have df (x : ℝ) : HasDerivAt f (g x) x := (h.d0 x).inv (h.u_pos x).ne'
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope f g hs cf.continuousOn (fun y _ => df y)
  have up : g x ≤ a := (div_le_iff₀ (sq_pos_of_pos (h.u_pos _))).mpr
    ((neg_le_abs _).trans (h.ds x))
  rw [hx,div_le_iff₀ (sub_pos.mpr hs)] at up
  unfold f at up
  field_simp at up
  linarith only [up]

theorem half {x t : ℝ} (ht : t ∈ Icc x (x+1/(a*w.u x))) : w.u x ≤ 2*w.u t := by
  have ax := mul_pos h.scale (h.u_pos x)
  have b : t-x ≤ 1/(a*w.u x) := by linarith only [ht.2]
  rw [le_div_iff₀ ax] at b
  have q : 1+a*(t-x)*w.u x ≤ 2 := by linarith only [b]
  exact (h.stays ht.1).trans (mul_le_mul_of_nonneg_right q (h.u_pos t).le)

end Valid

end

section

open Real MeasureTheory
open scoped Interval

namespace Jet
variable (p : Jet)

def startAt (x : ℝ) : Jet where
  k := fun s => p.k (s+x)
  dk := fun s => p.dk (s+x)
  ddk := fun s => p.ddk (s+x)
  d0 s := HasDerivAt.comp_add_const s x (p.d0 (s+x))
  d1 s := HasDerivAt.comp_add_const s x (p.d1 (s+x))
  c2 := p.c2.comp (continuous_id.add continuous_const)

theorem arc {x l : ℝ} (hl : 0 < l) :
    l * |p.k x|^2 ≤ 100*(∫ s in x..x+l, p.k s^2) ∨
      |p.k x|^6 ≤ 1600*(∫ s in x..x+l, p.k s^2)*(∫ s in x..x+l, p.F s^2) := by
  have e : (p.startAt x).energy l = (∫ s in x..x+l, p.k s^2)/2 := by
    unfold energy
    change (∫ s in (0:ℝ)..l, p.k (s+x)^2)/2=_
    rw [intervalIntegral.integral_comp_add_right (fun s => p.k s^2),zero_add,add_comm l x]
  have d : (p.startAt x).diss l = (∫ s in x..x+l, p.F s^2) := by
    unfold diss
    change (∫ s in (0:ℝ)..l, p.F (s+x)^2)=_
    rw [intervalIntegral.integral_comp_add_right (fun s => p.F s^2),zero_add,add_comm l x]
  have z := (p.startAt x).local_L2 hl
  rw [e,d,show (p.startAt x).k 0 = p.k x by simp [startAt] ] at z
  rcases z with h|h
  · left; linarith only [h]
  · right; linarith only [h]

end Jet

/-- Integrate over any nonrepeating arc, including one through the origin. -/
theorem portion_le {f : ℝ → ℝ} {L l x : ℝ} (cf : Continuous f) (pf : Function.Periodic f L)
    (nf : ∀ s, 0 ≤ f s) (hl : 0 ≤ l) (hL : l ≤ L) :
    (∫ s in x..x+l, f s) ≤ ∫ s in (0:ℝ)..L, f s := by
  have q := intervalIntegral.integral_mono_interval (μ:=volume)
    (le_refl x) (le_add_of_nonneg_right hl) (add_le_add_right hL x)
    (Eventually.of_forall nf) (cf.intervalIntegrable ..)
  rw [pf.intervalIntegral_add_eq x 0,zero_add] at q
  exact q

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem portion {x l : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (pf : Function.Periodic f L)
    (hl : 0 ≤ l) (hL : l ≤ L) (hs : l ≤ 1/(a*w.u x)) :
    w.u x^3 * (∫ s in x..x+l, f s^2) ≤
      8 * ∫ s in (0:ℝ)..L, w.W s * f s^2 := by
  have E : Continuous (fun s => f s^2) := cf.pow 2
  have C : Continuous (fun s => w.W s * f s^2) := h.cW.mul E
  have per : Function.Periodic (fun s => w.W s * f s^2) L := by
    intro s
    simp only [Window.W,h.pu s,pf s]
  have q := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun s => w.u x^3*f s^2) (g:=fun s => 8*(w.W s*f s^2))
    (le_add_of_nonneg_right (a:=x) hl)
    ((E.const_mul _).intervalIntegrable ..) ((C.const_mul _).intervalIntegrable ..)
    (by
      intro s hs'
      have u := pow_le_pow_left₀ (h.u_pos x).le
        (h.half (t:=s) ⟨hs'.1,hs'.2.trans (add_le_add_right hs x)⟩) 3
      dsimp [Window.W]
      linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (f s))])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_left (portion_le C per
    (fun s => mul_nonneg (h.W_pos s).le (sq_nonneg _)) hl hL) (by norm_num))

end Valid

end

section

open Real MeasureTheory
open scoped Interval

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

/-- A scale-adapted pointwise alternative with a single pair of weighted
integrals. The weight has exactly the cubic power needed by this proof. -/
theorem weighted_peak (x : ℝ) :
    w.u x^2*p.k x^2 ≤ 1600*a*w.P p L ∨
      (w.u x^2*p.k x^2)^3 ≤ 204800*w.P p L*w.Z p L := by
  let l := 1/(a*w.u x)
  have ax := mul_pos h.scale (h.u_pos x)
  have lp : 0 < l := one_div_pos.mpr ax
  have kp : Function.Periodic (fun s => p.k s^2) L :=
    fun s => congrArg (· ^ 2) (h.period s)
  have fp : Function.Periodic (fun s => p.F s^2) L :=
    fun s => congrArg (· ^ 2) (h.F s)
  have first (hL : l ≤ L) (q : l*|p.k x|^2 ≤ 100*(∫ s in x..x+l, p.k s^2)) :
      w.u x^2*p.k x^2 ≤ 1600*a*w.P p L := by
    rw [sq_abs] at q
    have hb := h.portion p.ck h.period lp.le hL (show l ≤ l by rfl)
    have u := h.u_pos x
    have v : w.u x^2*p.k x^2 = (a*w.u x^3)*(l*p.k x^2) := by
      dsimp [l]
      rw [one_div]
      have na := h.scale.ne'
      field_simp [na]
    rw [v]
    have ap := h.scale
    unfold Window.P
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ a*w.u x^3 by positivity),
      mul_le_mul_of_nonneg_left hb ap.le]
  have second (r : ℝ) (hr : 0 < r) (hL : r ≤ L) (hs : r ≤ l)
      (q : |p.k x|^6 ≤ 1600*(∫ s in x..x+r, p.k s^2)*(∫ s in x..x+r, p.F s^2)) :
      (w.u x^2*p.k x^2)^3 ≤ 204800*w.P p L*w.Z p L := by
    have b := h.portion p.ck h.period hr.le hL hs
    have d := h.portion p.cF h.F hr.le hL hs
    have nd := intervalIntegral.integral_nonneg_of_forall (μ:=volume)
      (le_add_of_nonneg_right (a:=x) hr.le) (fun s => sq_nonneg (p.F s))
    have g : 0 ≤ ∫ s in (0:ℝ)..L, w.W s*p.k s^2 :=
      intervalIntegral.integral_nonneg_of_forall h.pos.le
        (fun s => mul_nonneg (h.W_pos s).le (sq_nonneg _))
    have u := h.u_pos x
    have z := mul_le_mul b d (by positivity) (by positivity)
    rw [show |p.k x|^6=(|p.k x|^2)^3 by ring,sq_abs] at q
    unfold Window.P Window.Z
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ w.u x^6 by positivity),z]
  rcases le_total l L with q | q
  · rcases p.arc (x:=x) lp with f | f
    · exact Or.inl (first q f)
    · exact Or.inr (second l lp q le_rfl f)
  · right
    apply second L h.pos le_rfl q
    rw [kp.intervalIntegral_add_eq x 0,fp.intervalIntegral_add_eq x 0,zero_add]
    have r := h.toLoop.closed x
    have d := mul_nonneg h.E h.D
    unfold Jet.energy Jet.diss at r d
    linarith only [r,d]

theorem max_weighted : ∃ M, 0 ≤ M ∧
    (∀ s ∈ Icc 0 L, w.u s^2*p.k s^2 ≤ M) ∧
    (M ≤ 1600*a*w.P p L ∨ M^3 ≤ 204800*w.P p L*w.Z p L) := by
  have c : Continuous (fun s => w.u s^2*p.k s^2) := (h.cu.pow 2).mul (p.ck.pow 2)
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.pos.le) c.continuousOn
  exact ⟨_,mul_nonneg (sq_nonneg _) (sq_nonneg _),fun _ hs => m hs,h.weighted_peak x⟩

end Valid

end

end MigrationGeometry.Stress
