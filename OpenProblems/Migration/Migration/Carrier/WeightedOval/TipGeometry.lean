import Migration.Carrier.WeightedOval.WeightedIntegrals

/-! # Curvature tests and the odd remainder near the two turns -/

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

/-- Dimensionless vertical coordinate of the initial curve. -/
structure Height (γ : ℝ → ℂ) (N : ℝ) (f : ℝ → ℝ) : Prop extends Shape γ N where
  imag : ∀ q, (γ q).im=N*f q
  vertical : ContDiff ℝ ∞ f

namespace Height
variable (h : Height γ N f)
include h

theorem dx (q : ℝ) : (deriv γ q).re = -(N*sin q) := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q
    ((h.smooth.differentiable (by simp)) q).hasDerivAt
  change HasDerivAt (fun y => (γ y).re) (deriv γ q).re q at d
  simp only [h.real] at d
  simpa only [mul_neg] using d.unique ((Real.hasDerivAt_cos q).const_mul N)

theorem dy (q : ℝ) : (deriv γ q).im=N*deriv f q := by
  have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q
    ((h.smooth.differentiable (by simp)) q).hasDerivAt
  change HasDerivAt (fun y => (γ y).im) (deriv γ q).im q at d
  simp only [h.imag] at d
  exact d.unique (((h.vertical.differentiable (by simp)) q).hasDerivAt.const_mul N)

theorem dxx (q : ℝ) : (deriv (deriv γ) q).re= -(N*cos q) := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q
    (((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp)) q).hasDerivAt
  change HasDerivAt (fun y => (deriv γ y).re) (deriv (deriv γ) q).re q at d
  simp only [h.dx] at d
  exact d.unique (((Real.hasDerivAt_sin q).const_mul N).neg)

theorem dyy (q : ℝ) : (deriv (deriv γ) q).im=N*iteratedDeriv 2 f q := by
  have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q
    (((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp)) q).hasDerivAt
  change HasDerivAt (fun y => (deriv γ y).im) (deriv (deriv γ) q).im q at d
  simp only [h.dy] at d
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  exact d.unique ((((contDiff_infty_iff_deriv.mp h.vertical).2.differentiable
    (by simp)) q).hasDerivAt.const_mul N)

end Height

end

/-! ## Exact curvature and bending density in the old angle -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
namespace Height
variable (h : Height γ N f)
include h

theorem speed_eq (q : ℝ) :
    Flow.speed γ q=N*width (deriv f q) (sin q) := by
  have i : 0≤width (deriv f q) (sin q) := Real.sqrt_nonneg _
  have n := h.pos
  apply (pow_left_inj₀ (h.toShape.speed_pos q).le (by positivity) (by decide : 2≠0)).mp
  rw [Flow.speed,Complex.sq_norm,Complex.normSq_apply,h.dx,h.dy,mul_pow,width_sq]
  ring

theorem width_ne (q : ℝ) : 0<width (deriv f q) (sin q) := by
  have d := h.toShape.speed_pos q
  rw [h.speed_eq] at d
  exact pos_of_mul_pos_right d h.pos.le

theorem curvature_eq (q : ℝ) :
    Flow.curvature γ q = (cos q*deriv f q - sin q*iteratedDeriv 2 f q) /
      (N*width (deriv f q) (sin q)^3) := by
  have n := h.pos
  have w := h.width_ne q
  have d := ((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp)) q
  have e : Complex.normSq (deriv γ q) = (N*width (deriv f q) (sin q))^2 := by
    rw [←h.speed_eq,Flow.speed,Complex.sq_norm]
  rw [Modulation.curvature d (h.regular q),Modulation.logSlope,Complex.div_im,
    h.speed_eq,h.dx,h.dy,h.dxx,h.dyy,e]
  field_simp
  ring

theorem density (q : ℝ) :
    bending γ q = (cos q*deriv f q - sin q*iteratedDeriv 2 f q)^2 /
      (N*width (deriv f q) (sin q)^5) := by
  have n := h.pos
  have w := h.width_ne q
  rw [bending,h.curvature_eq,h.speed_eq]
  field_simp

end Height

end

/-! ## A slope and second derivative test for the middle of the curve -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}

theorem middle_numerator (i : |c|≤1) (e : |z|≤|s|) (j : 1+|w|≤a*N*|s|^2) :
    |c*z-s*w| ≤ a*N*|s|^3 := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have v := (mul_le_of_le_one_left (abs_nonneg z) i).trans e
  linear_combination v+|s| *j

theorem middle_speed (e : |z|≤|s|) : width z s≤2*|s| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [width_sq,mul_pow,sq_abs]
  have i := pow_le_pow_left₀ (abs_nonneg z) e 2
  rw [sq_abs,sq_abs] at i
  linarith only [i,sq_nonneg s]

namespace Height
variable (h : Height γ N f)
include h

theorem middle (k : |deriv f q|≤|sin q|) (p : 0≤a)
    (j : 1+|iteratedDeriv 2 f q|≤a*N*|sin q|^2) (b : a^2≤δ^23) :
    Middle γ N δ q := by
  have n := h.pos
  have t := h.width_ne q
  refine ⟨?_,?_⟩
  · rw [h.speed_eq]
    linarith only [mul_le_mul_of_nonneg_left (middle_speed k) n.le]
  have c : |Flow.curvature γ q|≤a := by
    rw [h.curvature_eq,abs_div,abs_of_pos (by positivity : 0<N*width (deriv f q) (sin q)^3),
      div_le_iff₀ (by positivity),←mul_assoc]
    apply (middle_numerator (Real.abs_cos_le_one _) k j).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le_width _ _) _) (by positivity)
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) c 2).trans b

end Height

end

/-! ## Control of the speed degeneracy close to a turn -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}

theorem tip_width (k : 1≤C) (b : 0<d) (e : d≤C*(|s|+|z|)) :
    width d s ≤ 3*C*width z s := by
  have i := abs_le_width z s
  have j : |z|≤width z s := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have l : width d s ≤ |s|+d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [width_sq]
    nlinarith only [sq_abs s,mul_nonneg (abs_nonneg s) b.le]
  have m : 0≤C := zero_le_one.trans k
  have t : 0≤width z s := Real.sqrt_nonneg _
  linear_combination l + i + e + C*(i+j) + width z s*k

theorem tip_numerator (k : 0≤C) (i : |c|≤1) (e : |z| ≤ C*d) (p : |w| ≤ C) :
    |c*z-s*w| ≤ 2*C*width d s := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have j := (mul_le_of_le_one_left (abs_nonneg z) i).trans e
  linear_combination j + |s| *p+C*(scale_le d s + abs_le_width d s)

theorem tip_density (k : 1≤C) (b : 0<d) (n : 0<N) (r : 0<width z s)
    (e : d≤C*(|s|+|z|)) (j : |z|≤C*d) (p : |w|≤C) (i : |c|≤1) :
    (c*z-s*w)^2/(N*width z s^5) ≤ (972*C^7)/(N*d^2)*kernel d s := by
  have a := zero_lt_one.trans_le k
  have q := width_pos b s
  have v := pow_le_pow_left₀ (abs_nonneg _) (tip_numerator (s:=s) a.le i j p) 2
  rw [sq_abs] at v
  rw [kernel]
  field_simp
  have l := pow_le_pow_left₀ q.le (tip_width k b e) 5
  linear_combination width d s^3*v + (4*C^2)*l

end

/-! ## Offset, turn speed and thickness suffice at each cap -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
namespace Height
variable (h : Height γ N f)
include h

theorem cap (k : 1≤C) (a : 0<d)
    (y : 2≤δ^4*U) (r : U≤(γ q).im)
    (t : 15552*C^7 ≤ δ^30*U^3*N*d^2)
    (e : d≤C*(|sin q|+|deriv f q|)) (j : |deriv f q|≤C*d) (p : |iteratedDeriv 2 f q|≤C) :
    Cap γ δ d q := by
  have n := h.pos
  have b := zero_lt_one.trans_le k
  have u : 0<U := pos_of_mul_pos_right (by linarith only [y] : 0<δ^4*U) (by positivity)
  refine ⟨y.trans (mul_le_mul_of_nonneg_left r (by positivity)),?_⟩
  rw [h.density]
  apply (mul_le_mul_of_nonneg_left (tip_density k a n (h.width_ne q) e j p
    (Real.abs_cos_le_one q)) (by norm_num : (0:ℝ)≤16)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (kernel_nn a _)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have o := pow_le_pow_left₀ u.le r 3
  linear_combination t + (δ^30*N*d^2)*o

end Height

end

/-! ## A global comparison with the nearest zero of sine -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}

theorem short_sine (p : |x|≤π/2) : |x| ≤ 2*|sin x| := by
  have r : sin |x|≤|sin x| := by
    rcases le_total 0 x with q|q
    · rw [abs_of_nonneg q]; exact le_abs_self _
    rw [abs_of_nonpos q,Real.sin_neg]
    exact neg_le_abs _
  have i := (Real.mul_le_sin (abs_nonneg x) p).trans r
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at i
  linarith only [i,mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg (sin x))]

theorem close_turn (q : ℝ) : ∃ t, sin t=0 ∧ |q-t| ≤ 2*|sin q| := by
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.pi_pos q (-π/2)
  rw [zsmul_eq_mul] at h
  have a : |q-(n:ℝ)*π|≤π/2 :=
    abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  refine ⟨(n:ℝ)*π,Real.sin_int_mul_pi n,?_⟩
  simpa only [Real.sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
    using short_sine a

theorem angle_change (r : ∀ x, HasDerivAt f (g x) x) (k : ∀ x, |g x|≤C) (x y : ℝ) :
    |f x-f y| ≤ C*|x-y| := by
  have j : Continuous f := continuous_iff_continuousAt.mpr fun a => (r a).continuousAt
  have s {a b : ℝ} (i : a<b) : |f b-f a|≤C*|b-a| := by
    obtain ⟨t,_,u⟩ := exists_hasDerivAt_eq_slope f g i j.continuousOn (fun v _ => r v)
    have h := k t
    rwa [u,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr i.ne'))] at h
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact s h
  · simp [h]
  exact s h

end

/-! ## Derivative bounds uniform in the odd heat band -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}

theorem band_price (n : 1≤N) (b : S.m=count N) :
    2*(S.m:ℝ)*Parameters.peak N ≤ 4 := by
  have i := (ceil_bound n).2
  have j := peak_pos (lt_of_lt_of_le zero_lt_one n)
  rw [b]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i (by norm_num : (0:ℝ)≤2)) j.le).trans
  have r : N^(23/100:ℝ)*Parameters.peak N≤1 := by
    rw [Parameters.peak,←Real.rpow_add (by linarith : 0<N)]
    exact Real.rpow_le_one_of_one_le_of_nonpos n (by norm_num)
  linarith only [r]

theorem unit_at_turn (i : sin q=0) : |cos q|=1 := by
  apply (pow_left_inj₀ (abs_nonneg _) zero_le_one (by decide : 2≠0)).mp
  simpa only [sq_abs,i,zero_pow (by decide : 2≠0),zero_add,one_pow]
    using (Real.sin_sq_add_cos_sq q)

theorem band_slopes (S : Band) (p : 0≤e) (i : e≤d) (k : d≤1)
    (j : 2*(S.m:ℝ)*d≤4) (q : ℝ) :
    |S.Z e d 0 q|≤2*d ∧ |S.Zq e d 0 q|≤5 := by
  have a := p.trans i
  have b := S.Z_size a le_rfl e q
  have c := S.Zq_size a le_rfl e q
  have u : |e*cos q| ≤ e := by
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (Real.abs_cos_le_one _)
  have v : |e*sin q| ≤ e := by
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (Real.abs_sin_le_one _)
  constructor
  · exact (abs_le.mpr ⟨by linarith [(abs_le.mp b).1,(abs_le.mp u).1],
      by linarith [(abs_le.mp b).2,(abs_le.mp u).2]⟩)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp c).1,(abs_le.mp v).2],
    by linarith [(abs_le.mp c).2,(abs_le.mp v).1]⟩

end

/-! ## The terminal remainder controls both turns at every frequency -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}

/-- The unscaled contribution of the odd band and the smooth correction. -/
def tail (S : Band) (e d : ℝ) (G : ℝ → ℝ) (q : ℝ) := S.U e d 0 q+G q

structure TailBound (f : ℝ → ℝ) (e d : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  small : ∀ q, |f q|≤6*e
  slope : ∀ q, |deriv f q|≤3*d
  second : ∀ q, |iteratedDeriv 2 f q|≤6
  turns : ∀ q, sin q=0 → d≤|deriv f q|

theorem tail_bound (p : 0≤e) (i : e≤d) (k : d≤1) (j : 2*(S.m:ℝ)*d≤4)
    (a : ∀ q, |S.U e d 0 q|≤5*e) (m : ContDiff ℝ ∞ G) (b : ∀ q, |G q|≤e)
    (c : ∀ q, |deriv G q|≤e) (l : ∀ q, |iteratedDeriv 2 G q|≤1) :
    TailBound (tail S e d G) e d := by
  have g := contDiff_infty_iff_deriv.mp m
  have r : ContDiff ℝ ∞ (S.U e d 0) :=
    (S.U_smooth e d).comp (f:=fun x : ℝ => ((0:ℝ),x)) (contDiff_const.prodMk contDiff_id)
  have v : deriv (tail S e d G) = fun q => S.Z e d 0 q + deriv G q :=
    funext fun x => ((S.U_q e d 0 x).add ((g.1 x).hasDerivAt)).deriv
  refine ⟨r.add m,fun q => (abs_add_le _ _).trans (by linarith only [a q,b q]),?_,?_,?_⟩
  · intro q
    rw [v]
    exact (abs_add_le _ _).trans (by linarith only [(band_slopes S p i k j q).1,c q,i])
  · intro q
    have y := l q
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at y ⊢
    erw [v,((S.Z_q e d 0 q).add ((g.2.differentiable (by simp) q).hasDerivAt)).deriv]
    exact (abs_add_le _ _).trans (by linarith only [(band_slopes S p i k j q).2,y])
  intro q u
  simp only [v,S.turn u,S.tip]
  have e₁ : |(e+d)*cos q|=e+d := by rw [abs_mul,unit_at_turn u,mul_one,abs_of_nonneg (by linarith)]
  have w := abs_sub_abs_le_abs_sub ((e+d)*cos q) (-deriv G q)
  rw [sub_neg_eq_add,abs_neg,e₁] at w
  linarith only [w,c q]

end

/-! ## The scaled initial oval and its physical remainder at the turns -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}

theorem TailBound.lower (u : TailBound g e d) (q : ℝ) :
    d ≤ 12*(|sin q| + |deriv g q|) := by
  obtain ⟨t,i,k⟩ := close_turn q
  have r := (contDiff_infty_iff_deriv.mp u.smooth).2
  have a (x : ℝ) : |deriv (deriv g) x|≤6 := by
    have l := u.second x
    rwa [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at l
  have l := angle_change (fun x => (r.differentiable (by simp) x).hasDerivAt) a q t
  rw [abs_sub_comm (deriv g q)] at l
  linarith only [u.turns t i,abs_sub_abs_le_abs_sub (deriv g t) (deriv g q),l,k,
    abs_nonneg (deriv g q)]

variable (h : Start F κ n S H G Z)
include h

theorem start_height : Height (zoom n (oval H)) n H := by
  have i := h.range.large
  have s : ContDiff ℝ ∞ (Z 0) := LengthFrame.Smooth.row h.motion.smooth 0
  have k := h.motion.immersed 0 le_rfl
  rw [h.motion.start] at s k
  exact ⟨⟨by linarith,fun x => by rw [←h.motion.start,h.real],s,k⟩,
    fun x => by rw [←h.motion.start,h.imag],h.height⟩

theorem start_tail :
    TailBound (tail S (base n κ) (Parameters.peak n) G) (base n κ) (Parameters.peak n) := by
  have k : (1:ℝ)≤n := by linarith only [h.range.large]
  have p : (0:ℝ)<n := zero_lt_one.trans_le k
  have i := base_pos p κ
  have z : amplitude n κ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos k (neg_nonpos.mpr h.range.power.1)
  have r := Real.rpow_le_one (show 0≤amplitude n κ from (Real.rpow_pos_of_pos p _).le)
    z (by norm_num : (0:ℝ)≤1/8)
  have b := mul_le_of_le_one_right i.le r
  refine tail_bound i.le (base_size k h.range.power).2
    (Real.rpow_le_one_of_one_le_of_nonpos k (by norm_num : -(78/100:ℝ)≤0)) (band_price k h.size)
    h.shape.odd_size h.remainder ?_ ?_ (fun q => (h.shape.second q).trans r)
  · intro q
    linarith only [h.shape.error q q,abs_nonneg (deriv G q),b]
  intro q
  linarith only [h.shape.error q q,abs_nonneg (G q),b]

end

/-! ## A locally constant lift over the terminal remainder -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}

theorem Height.constant_cap (h : Height γ N f) (b : 0<d) (o : TailBound g e d)
    (y : 2≤δ^4*U) (r : U≤N*f q)
    (t : 15552*12^7 ≤ δ^30*U^3*N*d^2)
    (k : f =ᶠ[𝓝 q] fun x => a+g x) : Cap γ δ d q := by
  have j := (contDiff_infty_iff_deriv.mp o.smooth).1
  have s : deriv f =ᶠ[𝓝 q] deriv g := by
    filter_upwards [k.eventuallyEq_nhds] with x hx
    exact hx.deriv_eq.trans (((j x).hasDerivAt.const_add a).deriv)
  have l := s.eq_of_nhds
  have m : iteratedDeriv 2 f q=iteratedDeriv 2 g q := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,
      iteratedDeriv_succ,iteratedDeriv_one]
    exact s.deriv_eq
  refine h.cap (by norm_num : (1:ℝ)≤12) b y (by rw [h.imag]; exact r) t ?_ ?_ ?_
  · rw [l]; exact o.lower q
  · rw [l]; linarith only [o.slope q,b]
  rw [m]
  linarith only [o.second q]

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.Height.dx
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.dyy
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.curvature_eq
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.density
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.middle
#print axioms MigrationGeometry.Carrier.WeightedOval.tip_density
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.cap
#print axioms MigrationGeometry.Carrier.WeightedOval.close_turn
#print axioms MigrationGeometry.Carrier.WeightedOval.angle_change
#print axioms MigrationGeometry.Carrier.WeightedOval.band_slopes
#print axioms MigrationGeometry.Carrier.WeightedOval.tail_bound
#print axioms MigrationGeometry.Carrier.WeightedOval.TailBound.lower
#print axioms MigrationGeometry.Carrier.WeightedOval.start_height
#print axioms MigrationGeometry.Carrier.WeightedOval.start_tail
#print axioms MigrationGeometry.Carrier.WeightedOval.Height.constant_cap
