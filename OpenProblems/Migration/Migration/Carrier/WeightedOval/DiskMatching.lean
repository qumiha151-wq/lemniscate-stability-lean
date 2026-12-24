import Migration.Carrier.WeightedOval.InitialOutline

/-! # A single upper-sheet phase comparison on each disk -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

theorem sine_lower (r : 0<ρ) (i : x∈Icc 0 π) (j : y∈Icc 0 π)
    (a : ρ≤sin x) (b : ρ≤sin y) {t : ℝ} (w : t∈Icc x y) :
    ρ≤sin t := by
  have h := w.2.trans j.2
  have k := i.1.trans w.1
  have m := cos_le_cos_of_nonneg_of_le_pi i.1 h w.1
  have n := cos_le_cos_of_nonneg_of_le_pi k j.2 w.2
  have d := sin_nonneg_of_nonneg_of_le_pi k h
  rcases le_total 0 (cos t) with u|u
  · have e := pow_le_pow_left₀ u m 2
    nlinarith only [a,r,d,e,sin_sq_add_cos_sq x,sin_sq_add_cos_sq t]
  have e := pow_le_pow_left₀ (neg_nonneg.mpr u) (neg_le_neg n) 2
  nlinarith only [b,r,d,e,sin_sq_add_cos_sq y,sin_sq_add_cos_sq t]

theorem chord_ordered (r : 0<ρ) (i : x∈Icc 0 π) (j : y∈Icc 0 π)
    (a : ρ≤sin x) (b : ρ≤sin y) (o : x<y) :
    ∃ t, ρ≤sin t ∧ |t-x|≤|x-y| ∧ |t-y|≤|x-y| ∧
      cos x-cos y= -sin t*(x-y) := by
  obtain ⟨t,m,e⟩ := exists_hasDerivAt_eq_slope cos (fun q => -sin q)
    o continuous_cos.continuousOn (fun q _ => hasDerivAt_cos q)
  refine ⟨t,sine_lower r i j a b (Ioo_subset_Icc_self m),?_,?_,?_⟩
  · rw [abs_of_pos (sub_pos.mpr m.1),abs_of_neg (sub_neg.mpr o)]
    linarith only [m.2]
  · rw [abs_of_neg (sub_neg.mpr m.2),abs_of_neg (sub_neg.mpr o)]
    linarith only [m.1]
  rw [eq_div_iff (sub_ne_zero.mpr o.ne')] at e
  linarith only [e]

theorem chord (r : 0<ρ) (i : x∈Icc 0 π) (j : y∈Icc 0 π)
    (a : ρ≤sin x) (b : ρ≤sin y) :
    ρ*|x-y|≤|cos x-cos y| ∧
    |cos x-cos y+sin y*(x-y)|≤|x-y|^2 := by
  have g : ∃ t, ρ≤sin t ∧ |t-y|≤|x-y| ∧ cos x-cos y= -sin t*(x-y) := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨t,v,_,k,d⟩ := chord_ordered r i j a b h
      exact ⟨t,v,k,d⟩
    · subst x; exact ⟨y,b,le_rfl,by ring⟩
    obtain ⟨t,v,k,_,d⟩ := chord_ordered r j i b a h
    rw [abs_sub_comm y] at k
    exact ⟨t,v,k,by linarith only [d]⟩
  obtain ⟨t,v,k,d⟩ := g
  rw [d,abs_mul,abs_neg,abs_of_pos (r.trans_le v)]
  refine ⟨mul_le_mul_of_nonneg_right v (abs_nonneg _),?_⟩
  rw [show -sin t*(x-y)+sin y*(x-y) = -(sin t-sin y)*(x-y) by ring,
    abs_mul,abs_neg,sq]
  exact mul_le_mul_of_nonneg_right ((abs_sin_sub_sin_le ..).trans k) (abs_nonneg _)

end

/-! ## The phase error on a horizontal interval away from the tips -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

def phaseAt (N y u : ℝ) := N*y-(u-N*cos y)/sin y

structure Interval (N x y : ℝ) : Prop where
  left : x∈Icc 0 π
  right : y∈Icc 0 π
  low : Lift.width N≤sin x
  high : Lift.width N≤sin y

namespace Scales
variable (k : Scales N δ T)
include k

theorem close (e : Interval N x y) (u : Nearby N δ x y) :
    δ^4*N*Lift.width N*|x-y|≤4 := by
  have i := chord (Lift.width_pos k.pos) e.left e.right e.low e.high
  rw [mul_assoc (δ^4*N)]
  exact (mul_le_mul_of_nonneg_left i.1 (mul_nonneg (by positivity) k.pos.le)).trans u

theorem near_angle (e : Interval N x y) (u : Nearby N δ x y) :
    δ^4*|x-y| ≤ 4*Lift.width N^4 := by
  have t := mul_le_mul_of_nonneg_right (k.close e u) (by positivity : 0≤Lift.width N^4)
  linear_combination t+(δ^4*|x-y|)*k.room

theorem phase_remainder (e : Interval N x y) :
    Lift.width N * |N*x-phaseAt N y (N*cos x)| ≤ N*|x-y|^2 := by
  have p := k.pos
  have s := (Lift.width_pos p).trans_le e.high
  have i := chord (Lift.width_pos p) e.left e.right e.low e.high
  have r : sin y*(N*x-phaseAt N y (N*cos x)) =
      N*(cos x-cos y+sin y*(x-y)) := by
    unfold phaseAt
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_right e.high (abs_nonneg _)).trans
  rw [←abs_of_pos s,←abs_mul,r,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left i.2 p.le

theorem near_phase (e : Interval N x y) (u : Nearby N δ x y) :
    δ^8*|N*x-phaseAt N y (N*cos x)|≤16*Lift.width N^2 := by
  have p := k.pos
  have v := Lift.width_pos p
  have t := mul_le_mul (k.close e u) (k.near_angle e u) (by positivity) (by norm_num)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos v)
  linear_combination t + δ^8*Lift.width N * k.phase_remainder e

end Scales

end

/-! ## Uniform errors in angle, phase and lift on one disk -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
namespace Budget
variable (h : Budget F C N δ T)
include h

theorem margin (i : δ^8*v≤16*Lift.width N) : C*v ≤ δ^80 := by
  have k := h.geom
  have c := h.pos
  have u := h.small
  have v₀ : C*δ ≤ 1 := by linarith only [h.cost,mul_pos c u]
  apply le_of_mul_le_mul_left _ (pow_pos u 8)
  have s := k.width.trans (k.power (by decide : 90≤100))
  linear_combination C*i + (16*C)*s + 16*δ^89*v₀ +
    k.cost (by decide : 88<89) (by norm_num : (16:ℝ)≤2560000)

theorem angle_small (e : Interval N x y) (u : Nearby N δ x y) :
    C*|x-y| ≤ δ^80 := by
  have w := Lift.width_pos h.large
  have k := h.geom
  apply h.margin
  apply (mul_le_mul_of_nonneg_right (k.power (by decide : 4≤8)) (abs_nonneg _)).trans
  refine (k.near_angle e u).trans ?_
  linarith only [w,pow_le_of_le_one w.le (k.thin.trans k.unit) (by decide : 4≠0)]

theorem phase_small (e : Interval N x y) (u : Nearby N δ x y) :
    C*|N*x-phaseAt N y (N*cos x)|≤δ^80 := by
  have w := Lift.width_pos h.large
  have k := h.geom
  apply h.margin
  exact (k.near_phase e u).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one w.le (k.thin.trans k.unit) (by decide)) (by norm_num))

theorem lift_small (e : Interval N x y) (u : Nearby N δ x y) :
    N*|Lift.initial N x-Lift.initial N y|≤δ^80 := by
  have k := h.geom
  have w := Lift.width_pos h.large
  have j := mul_le_mul_of_nonneg_left (k.lift_change h.profile.lift x y) h.large.le
  rw [show N*(C*Lift.width N^2*|x-y|)=C*(N*Lift.width N^2*|x-y|) by ring] at j
  apply j.trans
  apply h.margin
  have n := h.large
  apply (mul_le_mul_of_nonneg_right (k.power (by decide : 4≤8)) (by positivity)).trans
  linear_combination Lift.width N * k.close e u + 12*w.le

end Budget

end

/-! ## Reflections preserve both the height and the leading graphical slope -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

def offset (F : Pulse.Family) (N δ z y : ℝ) :=
  N*z + F.gain (δ^12) y/2 + N*Lift.initial N y

def crest (F : Pulse.Family) (N δ z y t : ℝ) :=
  offset F N δ z y + δ^12*carrier F y*initialShape t

def tilt (F : Pulse.Family) (δ y t : ℝ) :=
  δ^12*F.A.shape y*deriv initialShape t

theorem wave_odd (x : ℝ) : deriv initialShape (-x) = -deriv initialShape x := by
  have a : initialShape ∘ (fun q => -q) = initialShape := by
    funext q
    simp only [Function.comp_apply,initialShape,mul_neg,cos_neg]
  have k := wave_smooth.differentiable (by simp)
  have r := (k (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  rw [a] at r
  linarith only [r.unique (k x).hasDerivAt]

theorem tilt_fold (F : Pulse.Family) (n : ℕ) (δ : ℝ) (m : cos x=cos y) :
    tilt F δ y (n*y) = tilt F δ x (n*x) := by
  have d : Function.Periodic (deriv initialShape) (2*π) := by
    simpa only [iteratedDeriv_one] using periodic_iter wave_period 1
  obtain ⟨k,e⟩ := cos_eq_cos_iff.mp m
  have p := F.A.periodic.int_mul k
  have g := (d.nat_mul n).int_mul k
  rcases e with e|e
  · rw [show y=x+k*(2*π) by rw [e]; ring,tilt,
      show (n:ℝ)*(x+k*(2*π))=n*x+k*(n*(2*π)) by ring,p x,g (n*x)]
    rfl
  rw [show y= -x+k*(2*π) by rw [e]; ring,tilt,
    show (n:ℝ)*(-x+k*(2*π))= -(n*x)+k*(n*(2*π)) by ring,
    p (-x),g (-(n*x)),wave_odd,F.A.shape_odd,tilt]
  ring

theorem crest_fold (F : Pulse.Family) (n : ℕ) (δ z : ℝ) (m : cos x=cos y) :
    crest F n δ z y (n*y) = crest F n δ z x (n*x) := by
  have h : angle x=angle y := by
    rw [angle,angle,abs_sin_eq_sqrt_one_sub_cos_sq,abs_sin_eq_sqrt_one_sub_cos_sq,m]
  have v := cosine_nat n m
  simp only [crest,offset,Family.gain,Lift.initial,Lift.height,Lift.argument,
    carrier,F.A.scaled,h,m,initialShape,cos_two_mul,v]

end

/-! ## Controlling the change of the frozen parameters -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
namespace Budget
variable (h : Budget F C N δ T)
include h

theorem change (d : ContDiff ℝ ∞ f) (b : Two f C) (e : Interval N x y) (u : Nearby N δ x y) :
    |f x-f y| ≤ δ^80 :=
  (angle_change (fun x => (d.differentiable (by simp) x).hasDerivAt) b.1 x y).trans
    (h.angle_small e u)

theorem wave_change (e : Interval N x y) (u : Nearby N δ x y) :
    |initialShape (N*x)-initialShape (phaseAt N y (N*cos x))|≤δ^80 ∧
      |deriv initialShape (N*x)-deriv initialShape (phaseAt N y (N*cos x))|≤δ^80 := by
  have d := contDiff_infty_iff_deriv.mp wave_smooth
  have r := h.phase_small e u
  exact ⟨(angle_change (fun x => (d.1 x).hasDerivAt) h.profile.wave.1 _ _).trans r,
    (angle_change (fun x => (d.2.differentiable (by simp) x).hasDerivAt) h.profile.wave.2
      _ _).trans r⟩

theorem offset_change (e : Interval N x y) (u : Nearby N δ x y) (z : ℝ) :
    |offset F N δ z x-offset F N δ z y| ≤ 2*δ^80 := by
  have i := h.change (F.gain_smooth h.gain) (h.profile.slow _ h.gain h.unit) e u
  rw [offset,offset,show ∀ a b c d e : ℝ, a+b/2+c*d-(a+e/2+c*Lift.initial N y)=
    (b-e)/2+c*(d-Lift.initial N y) by intros; ring]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos h.large]
  linarith only [i,h.lift_small e u,show 0≤δ^80 by positivity]

end Budget

end

/-! ## Comparing the oscillatory products on the same interval -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}

theorem product_change (i : |a-b|≤r) (j : |x-y|≤r) (v : |x|≤C) (w : |b|≤1) :
    |a*x-b*y|≤r*C+r := by
  have k := (abs_nonneg _).trans j
  have d := (abs_nonneg _).trans v
  rw [show a*x-b*y=(a-b)*x+b*(x-y) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul i v (abs_nonneg _) k)
    ((mul_le_mul w j (abs_nonneg _) zero_le_one).trans_eq (one_mul r))

namespace Budget
variable (h : Budget F C N δ T)
include h

theorem crest_change (e : Interval N x y) (u : Nearby N δ x y) (z : ℝ) :
    |crest F N δ z x (N*x)-crest F N δ z y (phaseAt N y (N*cos x))| ≤ 5*δ^80 := by
  have i := h.change (carrier_smooth F) h.profile.product e u
  have j := product_change i (h.wave_change e u).1 (wave_bound _) (carrier_bound _ _)
  rw [crest,crest,show ∀ a b c d r s t : ℝ, a+t*b*c-(d+t*r*s)=
    (a-d)+t*(b*c-r*s) by intros; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  linarith only [h.offset_change e u z,(mul_le_of_le_one_left (abs_nonneg _) h.unit).trans j]

theorem tilt_change (e : Interval N x y) (u : Nearby N δ x y) :
    |tilt F δ x (N*x)-tilt F δ y (phaseAt N y (N*cos x))| ≤ 2*δ^79 := by
  have i := h.change F.A.shape_smooth h.profile.envelope e u
  have b := F.A.bounded e.right
  have j := product_change i (h.wave_change e u).2 (h.profile.wave.1 _)
    ((abs_of_nonneg b.1).trans_le b.2)
  rw [tilt,tilt,mul_assoc,mul_assoc,←mul_sub,abs_mul]
  apply ((mul_le_of_le_one_left (abs_nonneg _) h.unit).trans j).trans
  have c : C*δ≤1 := by linarith only [h.cost]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg h.small.le 79),
    h.geom.power (by decide : 79≤80)]

end Budget

end

/-! ## Separating the small remainder on both sheets -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
namespace Outline
variable (h : Outline γ F C N δ T z f g)
include h

theorem crest_error (x : ℝ) :
    |N*f x - crest F N δ z x (N*x)| ≤ 6*δ^42 := by
  have p := h.limits.large
  have e : N*f x - crest F N δ z x (N*x) = N*g x := by
    rw [h.trace,packet,crest,offset]
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos p]
  exact h.rest x

theorem tilt_error (s : Lift.width N≤|sin x|) :
    |deriv f x-tilt F δ x (N*x)*sin x| ≤ δ^80*|sin x| := by
  have k := h.limits
  have d := k.small
  have c := k.pos
  have r := Lift.width_pos k.large
  have g : 7*C*Lift.width N≤δ^80 := by
    have u := k.geom.width.trans (k.geom.power (by decide : 81≤100))
    have l : 7*C*δ≤1 := by linarith only [k.cost]
    linear_combination 7*C*u+δ^80*l
  rw [show tilt F δ x (N*x)*sin x=δ^12*carrier F x*deriv initialShape (N*x) by
    rw [tilt,carrier];ring]
  apply (h.slope_error x).trans
  rw [sq,←mul_assoc]
  exact mul_le_mul g s r.le (by positivity)

theorem height_margin : 6*δ^42+5*δ^80≤δ^41/2 := by
  linarith only [h.limits.geom.power (by decide : 42≤80),
    h.limits.geom.cost (by decide : 41<42) (by norm_num : (22:ℝ)≤2560000)]

theorem slope_margin : δ^80+2*δ^79≤δ^41/2 := by
  linarith only [h.limits.geom.power (by decide : 79≤80),
    h.limits.geom.cost (by decide : 41<79) (by norm_num : (6:ℝ)≤2560000)]

end Outline

end

/-! ## Matching an entire disk on both sheets by one initial wave -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open EvenHeat
variable {ρ l T R K : ℝ}
open WaveFlow Pulse Pulse.Fold
variable {F : Pulse.Family} {n : ℕ}
variable {V : ℝ → ℝ → ℝ}
namespace Outline
variable (h : Outline γ F C n δ T z f g)
include h

omit h in
theorem nearby_angle (i : y∈Icc 0 π) (b : Lift.width n≤sin y)
    (a : Lift.width n≤|sin x|) (u : Nearby n δ x y) :
    ∃ q, cos x=cos q ∧ Interval n q y ∧ Nearby n δ q y := by
  obtain ⟨q,r,v,s⟩ := upper_angle x
  exact ⟨q,v.symm,⟨r,i,a.trans_eq s.symm,b⟩,by rwa [Nearby,v]⟩

theorem fits (i : y∈Icc 0 π) (b : Lift.width n≤sin y)
    (m : ∀ u, V 0 u = crest F n δ z y (phaseAt n y u))
    (d : ∀ u, spatial V 1 0 u = -tilt F δ y (phaseAt n y u))
    (x : ℝ) (a : Lift.width n≤|sin x|) (u : Nearby n δ x y) :
    Fits f n δ V x := by
  obtain ⟨q,v,j,w⟩ := nearby_angle i b a u
  constructor
  · rw [m]
    have e := h.limits.crest_change j w z
    rw [crest_fold F n δ z v,←v] at e
    exact (abs_sub_le _ (crest F n δ z x (n*x)) _).trans
      ((add_le_add (h.crest_error x) e).trans h.height_margin)
  rw [d,neg_mul,←sub_eq_add_neg]
  have e := h.limits.tilt_change j w
  rw [tilt_fold F n δ v,←v] at e
  apply (abs_sub_le _ (tilt F δ x (n*x)*sin x) _).trans
  rw [←sub_mul,abs_mul]
  apply le_trans (add_le_add (h.tilt_error a) (mul_le_mul_of_nonneg_right e (abs_nonneg _)))
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right h.slope_margin (abs_nonneg _)

theorem models (r : ∀ y ∈ Icc 0 π, Lift.width n≤sin y →
    ∃ V, Trial V ∧ Shallow V (δ^3) ∧ (∀ a, δ^37<V T a) ∧
      (∀ u, V 0 u = crest F n δ z y (phaseAt n y u)) ∧
      ∀ u, spatial V 1 0 u = -tilt F δ y (phaseAt n y u)) :
    Models f n δ T := by
  intro y i b
  obtain ⟨V,v,s,k,m,d⟩ := r y i b
  exact ⟨V,v,s,k,h.fits i b m d⟩

end Outline

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.sine_lower
#print axioms MigrationGeometry.Carrier.WeightedOval.chord
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.close
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.near_angle
#print axioms MigrationGeometry.Carrier.WeightedOval.Scales.near_phase
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.angle_small
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.phase_small
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.lift_small
#print axioms MigrationGeometry.Carrier.WeightedOval.wave_odd
#print axioms MigrationGeometry.Carrier.WeightedOval.tilt_fold
#print axioms MigrationGeometry.Carrier.WeightedOval.crest_fold
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.change
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.wave_change
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.offset_change
#print axioms MigrationGeometry.Carrier.WeightedOval.product_change
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.crest_change
#print axioms MigrationGeometry.Carrier.WeightedOval.Budget.tilt_change
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.crest_error
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.tilt_error
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.fits
#print axioms MigrationGeometry.Carrier.WeightedOval.Outline.models
