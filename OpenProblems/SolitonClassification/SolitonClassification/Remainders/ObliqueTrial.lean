import SolitonClassification.Excess.PrimitiveWindow

/-! # Rotation correction and cancellation across a general stress peak -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
def adjust (Z : ℂ) (b x : ℝ) :=
  pos1 Z b x + (↑(b*Z.im/2*x*sin x) : ℂ)

def slope (Z : ℂ) (b x : ℝ) :=
  vel1 Z b x + (↑(b*Z.im/2*(sin x+x*cos x)) : ℂ)

theorem adj_rate (Z : ℂ) (b x : ℝ) : HasDerivAt (adjust Z b) (slope Z b x) x := by
  apply ((dpos1 Z b x).add (((hasDerivAt_const_mul (b*Z.im/2)).mul
    (Real.hasDerivAt_sin x)).ofReal_comp)).congr_deriv
  unfold slope
  push_cast
  ring

theorem slope_rate (Z : ℂ) (b x : ℝ) : HasDerivAt (slope Z b)
    (-adjust Z b x-(b:ℂ)*I*((sin x:ℂ)+Z.im*I*(cos x:ℂ))) x := by
  apply ((dvel1 Z b x).add ((((Real.hasDerivAt_sin x).add
    ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).const_mul (b*Z.im/2)).ofReal_comp)).congr_deriv
  unfold adjust
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem exact_error (p : Profile) (Z W : ℂ) :
    ‖(p.D-1)*Z-(p.b:ℂ)*I*W‖≤p.b^2*‖Z‖+|p.b| *‖Z-W‖ := by
  rw [show (p.D-1)*Z-(p.b:ℂ)*I*W=((p.a:ℂ)-1)*Z+(p.b:ℂ)*I*(Z-W) by
    unfold Profile.D;ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  exact dilation_error p

theorem align_oblique (Z : ℂ) (x : ℝ) :
    ‖pos0 Z x-((sin x:ℂ)+Z.im*I*(cos x:ℂ))‖≤|Z.re| := by
  rw [show pos0 Z x-((sin x:ℂ)+Z.im*I*(cos x:ℂ))=(Z.re:ℂ)*(cos x:ℂ) by
    unfold pos0;linear_combination (cos x:ℂ)*(Complex.re_add_im Z).symm]
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem oblique (f : Stage p C) (i : e^2=1) :
    let q := f.side i
    Trial q (17*C^3*μ p^2) (stopAngle p C) (adjust (q.U 0) p.b) (slope (q.U 0) p.b) := by
  have c := f.cp
  have v := Excess.mesh_pos p
  refine ⟨by positivity,by simp [adjust,pos1],by simp [slope,vel1],
    fun t _ => adj_rate _ _ _,fun t j => ⟨_,slope_rate _ _ _,?_⟩⟩
  let q := f.side i
  let W : ℂ := (sin t:ℂ)+(q.U 0).im*I*(cos t:ℂ)
  change ‖p.D*q.U t-q.U t+(-adjust (q.U 0) p.b t-(p.b:ℂ)*I*W+adjust (q.U 0) p.b t)‖≤_
  rw [show p.D*q.U t-q.U t+(-adjust (q.U 0) p.b t-(p.b:ℂ)*I*W+adjust (q.U 0) p.b t)=
    (p.D-1)*q.U t-(p.b:ℂ)*I*W by ring]
  have b : ‖q.U t-W‖≤16*C*μ p := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (pos0 (q.U 0) t) _).trans
    have i₁ : ‖q.U t-pos0 (q.U 0) t‖≤9*C*μ p :=
      (f.basic i f.angle_lt f.stop_cos.ge f.angle_pos j).2
    have i₂ : ‖pos0 (q.U 0) t-W‖≤7*C*μ p :=
      (align_oblique _ _).trans (f.real_side i)
    linarith only [i₁,i₂]
  have w : p.b^2≤(C*μ p)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) f.speed 2
  refine (exact_error p _ _).trans ?_
  have h : C^2≤C^3 := pow_le_pow_right₀ f.large (by decide)
  have u : ‖q.U t‖≤C := f.cap i _
  linarith only [mul_le_mul w u (norm_nonneg _) (sq_nonneg _),
    mul_le_mul f.speed b (norm_nonneg _) (by positivity),mul_le_mul_of_nonneg_right h (sq_nonneg (μ p))]

end

/-! ## Momentum and position estimates on both peak intervals -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
def loss (p : Profile) (C x : ℝ) := 68*C^3*μ p^2+C*μ p^3/cos x^2

theorem loss_nonneg (p : Profile) (c : 0<C) (x : ℝ) : 0≤loss p C x := by
  have := Excess.mesh_pos p
  unfold loss
  positivity

theorem precise (f : Stage p C) (i : e^2=1) (j : x∈Icc 0 (stopAngle p C)) :
    let q := f.side i
    ‖q.V x-slope (q.U 0) p.b x‖≤loss p C x ∧
    ‖q.U x-adjust (q.U 0) p.b x‖≤137*C^3*μ p^2 := by
  have u := f.cp
  have v := Excess.mesh_pos p
  obtain ⟨M,w,k⟩ := f.budget i
  obtain ⟨a,b⟩ := w.compare (f.central i) f.angle_pos (oblique f i) x j
  have e := f.cosine j
  have h : C≤C^3 := by simpa only [pow_one] using pow_le_pow_right₀ f.large (by decide : 1≤3)
  constructor
  · refine a.trans (add_le_add ?_ (div_le_div_of_nonneg_right k (by positivity)))
    linarith only [mul_le_mul_of_nonneg_left (quarter_bound (j.2.trans_lt f.angle_lt))
      (by positivity : 0≤C^3*μ p^2)]
  have l := (div_le_div_of_nonneg_right k (v.le.trans e)).trans (cube_over v u.le e)
  linarith only [l,b,mul_le_mul_of_nonneg_right h (sq_nonneg (μ p))]

def axis (p : Profile) := (initial p).im

def model (v x : ℝ) := (cos x:ℂ)-(v:ℂ)*I*(sin x:ℂ)
def amplitude (v x : ℝ) := ‖model v x‖

theorem pair_slope (Z : ℂ) (b x : ℝ) :
    slope Z b x+conj (slope (-Z) b x)=2*model Z.im x := by
  apply Complex.ext
  · simp only [slope,model,Complex.add_re,Complex.conj_re,vel1_re,Complex.neg_re,
      Complex.neg_im,Complex.ofReal_re]
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin];ring
  simp only [slope,model,Complex.add_im,Complex.conj_im,vel1_im,Complex.neg_im,Complex.ofReal_im]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin];ring

theorem pair_adjust (Z : ℂ) (b x : ℝ) :
    (adjust Z b x).re+(adjust (-Z) b x).re=2*sin x := by
  simp only [adjust,Complex.add_re,pos1_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re]
  ring

end

/-! ## Cancellation of the first-order terms, without a small-axis hypothesis -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
theorem near_mean (f : Stage p C) (j : x∈Icc 0 (stopAngle p C)) :
    amplitude (axis p) x≤((f.side p₁).r x+(f.side m₁).r x)/2+loss p C x := by
  have v {e : ℝ} (i : e^2=1) : ‖slope ((f.side i).U 0) p.b x‖≤ (f.side i).r x+loss p C x := by
    have b := (precise f i j).1
    rw [norm_sub_rev] at b
    rw [←Dial.V_norm]
    linarith only [(norm_sub_norm_le _ _).trans b]
  have a := v p₁
  have b := v m₁
  rw [f.start,Complex.ofReal_one,one_mul] at a
  rw [f.start,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at b
  let Y := slope (initial p) p.b x
  let W := slope (-initial p) p.b x
  have k : ‖Y+conj W‖≤‖Y‖+‖W‖ := by simpa only [RCLike.norm_conj] using norm_add_le Y (conj W)
  unfold Y W at k
  rw [pair_slope,norm_mul,Complex.norm_ofNat] at k
  unfold amplitude axis
  linarith only [a,b,k]

theorem projection (f : Stage p C) (j : x∈Icc 0 (stopAngle p C)) :
    2*sin x-274*C^3*μ p^2≤((f.side p₁).U x).re+((f.side m₁).U x).re := by
  have v {e : ℝ} (i : e^2=1) :
      (adjust ((f.side i).U 0) p.b x).re-((f.side i).U x).re≤137*C^3*μ p^2 := by
    have b := (precise f i j).2
    rw [norm_sub_rev] at b
    rw [←Complex.sub_re]
    exact (Complex.re_le_norm _).trans b
  have a := v p₁
  have b := v m₁
  rw [f.start,Complex.ofReal_one,one_mul] at a
  rw [f.start,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at b
  linarith only [a,b,pair_adjust (initial p) p.b x]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.oblique
#print axioms ClosedSimilarity.Limits.Remainders.precise
#print axioms ClosedSimilarity.Limits.Remainders.pair_slope
#print axioms ClosedSimilarity.Limits.Remainders.pair_adjust
#print axioms ClosedSimilarity.Limits.Remainders.near_mean
#print axioms ClosedSimilarity.Limits.Remainders.projection
