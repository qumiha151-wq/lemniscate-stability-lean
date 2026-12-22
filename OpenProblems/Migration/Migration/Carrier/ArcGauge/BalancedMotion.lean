import Migration.Carrier.ArcGauge.MovingLabels

/-! # Equal speed and continuous vector velocity across both junctions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {w : ℝ → ℝ}

def parameter (γ : ℝ → ℂ) (r x : ℝ) := label γ (x+r)
def select (γ : ℝ → ℂ) (r x : ℝ) := γ (parameter γ r x)
def transport (X : ℝ → ℝ → ℂ) (w : ℝ → ℝ) (t : ℝ) := select (X t) (w t)

theorem unit_split {z : ℂ} (p : ‖z‖ = 1) (v : ℂ) :
    v = inner ℝ z v • z + inner ℝ (Complex.I*z) v • (Complex.I*z) := by
  rw [real_pair,normal_pair,Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,
    mul_comm v (conj z),Complex.re_add_im,mul_right_comm,Complex.conj_mul',p,Complex.ofReal_one,one_pow,one_mul]

theorem tangent_scale (n : deriv γ x ≠ 0) :
    deriv γ x = Flow.speed γ x • Flow.tangent γ x := by
  rw [Flow.tangent,Flow.arcDerivative,smul_inv_smul₀
    (show Flow.speed γ x ≠ 0 from norm_ne_zero_iff.mpr n)]

theorem parameter_d (d : Immersion a b X) (h : t ∈ Icc a b) (r x : ℝ) :
    HasDerivAt (parameter (X t) r)
      ((Flow.speed (X t) (parameter (X t) r x) / stretch (X t))⁻¹) x :=
  (point_x d h (x+r)).comp_add_const x r

theorem select_d (d : Immersion a b X) (h : t ∈ Icc a b) (r x : ℝ) :
    HasDerivAt (select (X t) r)
      (stretch (X t) • Flow.tangent (X t) (parameter (X t) r x)) x := by
  let u := parameter (X t) r x
  have n := d.speed t h u
  apply (((curve_d d h u).hasDerivAt).scomp x (parameter_d d h r x)).congr_deriv
  rw [tangent_scale n,inv_div]
  rw [smul_smul,div_mul_cancel₀ _ (show Flow.speed (X t) u ≠ 0 from norm_ne_zero_iff.mpr n)]

theorem select_velocity (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (h : t ∈ Icc a b) (r y : ℝ) :
    V t y + change κ (X t) (V t) r y • deriv (X t) y =
    normalSpeed κ (X t) y • Flow.normal (X t) y +
      (stretch (X t)*r + slide (X t) (V t) 0 + tangentFlux κ (X t) y) • Flow.tangent (X t) y := by
  have n := d.speed t h y
  have j : Flow.speed (X t) y ≠ 0 := norm_ne_zero_iff.mpr n
  have e := unit_split (tangent_norm n) (V t y)
  change V t y = slide (X t) (V t) y • Flow.tangent (X t) y +
    inner ℝ (Flow.normal (X t) y) (V t y) • Flow.normal (X t) y at e
  rw [v.normal t h] at e
  rw [e,tangent_scale n,change,smul_smul,div_mul_cancel₀ _ j,add_comm
    (slide (X t) (V t) y • Flow.tangent (X t) y),add_assoc,← add_smul]
  congr 2
  ring

end

/-! ## Choosing a moving origin with no dependence on the old tangential speed -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {w : ℝ → ℝ}

def fluxMean (κ : ℝ) (γ : ℝ → ℂ) :=
  (∫ y in (0:ℝ)..2*π, tangentFlux κ γ (label γ y)) / (2*π)

def phaseRate (κ : ℝ) (γ W : ℝ → ℂ) :=
  -(slide γ W 0 + fluxMean κ γ) / stretch γ

def balancedVelocity (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  normalSpeed κ γ x • Flow.normal γ x +
    (tangentFlux κ γ x - fluxMean κ γ) • Flow.tangent γ x

def Governs (X : ℝ → ℝ → ℂ) (κ a b : ℝ) (w : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => transport X w s x)
    (balancedVelocity κ (X t) (parameter (X t) (w t) x)) (Icc a b) t

theorem transported_time (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (p : a < b) (h : t ∈ Icc a b)
    (u : HasDerivWithinAt w (phaseRate κ (X t) (V t)) (Icc a b) t) (x : ℝ) :
    HasDerivWithinAt (fun s => transport X w s x)
      (balancedVelocity κ (X t) (parameter (X t) (w t) x)) (Icc a b) t := by
  have y := point_time d v p h (u.const_add x)
  apply (moving_derivative (U:=X) (slope_cont d)
    (fun _ k z => (curve_d d k z).hasDerivAt) h (v.time _ h _) y).congr_deriv
  rw [select_velocity d v h,phaseRate,mul_div_cancel₀ _ (stretch_pos d h).ne',balancedVelocity]
  change _ + (_ + _ + tangentFlux κ (X t) (point X t (x+w t))) • _ =
    _ + (tangentFlux κ (X t) (point X t (x+w t)) - _) • _
  congr 2
  ring

theorem mean_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (fun τ : Icc a b => fluxMean κ (X τ)) := by
  have k : Continuous (family a b (fun s y => tangentFlux κ (X s) (point X s y))) :=
    (flux_cont d κ).comp (continuous_fst.prodMk (point_cont d))
  exact ((primitive_cont k).comp (continuous_id.prodMk continuous_const)).div_const _

theorem phase_cont (d : Immersion a b X) (v : FaceVelocity a b κ X V) :
    Continuous (fun τ : Icc a b => phaseRate κ (X τ) (V τ)) :=
  ((((slide_cont d v).comp (continuous_id.prodMk continuous_const)).add
    (mean_cont d κ)).neg).div (stretch_cont d) (fun q => (stretch_pos d q.property).ne')

theorem phase_choice (d : Segment a b κ X) (p : a < b) (r : ℝ) :
    ∃ w, Continuous w ∧ w a = r ∧ Governs X κ a b w := by
  obtain ⟨V,v⟩ := d.faces p
  let R (t : ℝ) := phaseRate κ (X (projIcc a b p.le t)) (V (projIcc a b p.le t))
  have c : Continuous R := (phase_cont d.immersion v).comp continuous_projIcc
  have j (t : ℝ) := ((c.integral_hasStrictDerivAt a t).hasDerivAt).const_add r
  refine ⟨fun t => r+∫ x in a..t, R x,
    continuous_iff_continuousAt.mpr (fun t => (j t).continuousAt),by simp,?_⟩
  intro t h
  apply transported_time d.immersion v p h
  have e : R t = phaseRate κ (X t) (V t) := by unfold R; rw [projIcc_of_mem p.le h]
  exact ((j t).congr_deriv e).hasDerivWithinAt

end

/-! ## Continuous phases and matching time derivatives across a finite join -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {w u : ℝ → ℝ}

theorem Governs.congr (d : Governs X κ a b w) (p : EqOn u w (Icc a b)) :
    Governs X κ a b u := by
  intro t h x
  have e (s) (m : s ∈ Icc a b) : transport X u s x = transport X w s x := by
    rw [transport,transport,p m]
  have q := (d t h x).congr e (e _ h)
  rw [p h]
  exact q

theorem Governs.join (l : a ≤ c) (k : c ≤ b) (d : Governs X κ a c w)
    (e : Governs X κ c b w) : Governs X κ a b w := by
  intro t h x
  exact join_derivative (f:=fun s => transport X w s x)
    (g:=fun s => balancedVelocity κ (X s) (parameter (X s) (w s) x))
    l k (fun s v => d s v x) (fun s v => e s v x) h

def Choices (X : ℝ → ℝ → ℂ) (κ a b : ℝ) :=
  ∀ r : ℝ, ∃ w, Continuous w ∧ w a = r ∧ Governs X κ a b w

theorem Choices.join (l : a ≤ c) (k : c ≤ b) (d : Choices X κ a c)
    (e : Choices X κ c b) : Choices X κ a b := by
  intro r
  obtain ⟨w,i,g,h⟩ := d r
  obtain ⟨u,p,q,m⟩ := e (w c)
  let W (x : ℝ) := if x ≤ c then w x else u x
  have t : Continuous W :=
    i.if_le p continuous_id continuous_const (fun x y => by change x = c at y; rwa [y,eq_comm])
  refine ⟨W,t,by simp [W,l,g],Governs.join l k (h.congr ?_) (m.congr ?_)⟩
  · intro s v
    exact if_pos v.2
  intro s v
  rcases v.1.eq_or_lt with y|y
  · subst s
    simp [W,q]
  exact if_neg y.not_ge

theorem global_phase (d : Across a c b 0 X) : Choices X 0 a b :=
  Choices.join d.before.le (d.after.trans d.later).le (phase_choice d.early d.before)
    (Choices.join d.after.le d.later.le (phase_choice d.middle d.after)
      (phase_choice d.late d.later))

theorem parameter_cont (d : Immersion a b X) (p : Continuous w) :
    Continuous (family a b (fun s => parameter (X s) (w s))) :=
  (point_cont d).comp (continuous_fst.prodMk (continuous_snd.add
    (p.comp (continuous_subtype_val.comp continuous_fst))))

theorem balanced_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun s => balancedVelocity κ (X s))) :=
  ((d.normalSpeed_cont κ).smul d.normal).add
    (((flux_cont d κ).sub ((mean_cont d κ).comp continuous_fst)).smul d.tan)

theorem reindex_cont {E : Type} [TopologicalSpace E] {f : ℝ → ℝ → E} {g : ℝ → ℝ → ℝ}
    (p : Continuous (family a b f)) (q : Continuous (family a b g)) :
    Continuous (family a b (fun t x => f t (g t x))) := by
  have e : Continuous (fun y : Cylinder a b => (y.1,family a b g y)) :=
    continuous_fst.prodMk q
  exact p.comp e

theorem new_time_cont (d : Immersion a b X) (κ : ℝ) (p : Continuous w) :
    Continuous (family a b (fun s x =>
      balancedVelocity κ (X s) (parameter (X s) (w s) x))) :=
  reindex_cont (balanced_cont d κ) (parameter_cont d p)

end

/-! ## An equal-speed parametrization with a continuous vector velocity through the junctions -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {w : ℝ → ℝ}

theorem same_set (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ) :
    Set.range (select (X t) r) = Set.range (X t) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨parameter (X t) r y,rfl⟩
  rintro ⟨y,rfl⟩
  refine ⟨coordinate (X t) y-r,?_⟩
  change X t (point X t (coordinate (X t) y-r+r)) = X t y
  rw [sub_add_cancel,label_coord d h]

theorem select_cycle (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ) :
    Function.Periodic (select (X t) r) (2*π) := by
  intro x
  change X t (point X t (x+2*π+r)) = X t (point X t (x+r))
  rw [add_right_comm,point_shift d h,d.closed _ h]

theorem select_speed (d : Immersion a b X) (h : t ∈ Icc a b) (r x : ℝ) :
    Flow.speed (select (X t) r) x = stretch (X t) := by
  rw [Flow.speed,(select_d d h r x).deriv,norm_smul,tangent_norm (d.speed t h _),
    Real.norm_of_nonneg (stretch_pos d h).le,mul_one]

theorem select_tangent (d : Immersion a b X) (h : t ∈ Icc a b) (r x : ℝ) :
    Flow.tangent (select (X t) r) x = Flow.tangent (X t) (parameter (X t) r x) := by
  change _⁻¹ • deriv (select (X t) r) x = _
  rw [select_speed d h,(select_d d h r x).deriv,inv_smul_smul₀ (stretch_pos d h).ne']

structure Balanced (a b : ℝ) (X Y : ℝ → ℝ → ℂ) : Prop where
  place : ∀ t ∈ Icc a b, Set.range (Y t) = Set.range (X t)
  cycle : ∀ t ∈ Icc a b, Function.Periodic (Y t) (2*π)
  scale : ∀ t ∈ Icc a b, ∀ x, Flow.speed (Y t) x = stretch (X t)
  space : SmoothInSpace a b 1 Y
  time : ∃ V : ℝ → ℝ → ℂ, Continuous (family a b V) ∧
    ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => Y s x) (V t x) (Icc a b) t

theorem trace_zero (c : Continuous (family a b V)) : SmoothInSpace a b 0 V := by
  refine ⟨fun q => ?_,?_⟩
  · rw [Nat.cast_zero,contDiff_zero]
    exact at_slice c q.property
  intro i k
  rw [Nat.eq_zero_of_le_zero k,Damped.zero_jet]
  exact c

theorem trace_next {j : ℕ} (c : Continuous (family a b X))
    (d : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (X t) (V t x) x)
    (v : SmoothInSpace a b j V) : SmoothInSpace a b (j+1) X :=
  SpatialTrace.primitive (g:=family a b V) c
    (fun q x => (d _ q.property x).differentiableAt)
    (fun q => funext fun x => (d _ q.property x).deriv) v

theorem transport_space (d : Immersion a b X) (p : Continuous w) :
    SmoothInSpace a b 1 (transport X w) := by
  have u := parameter_cont d p
  have e : Continuous (family a b (transport X w)) :=
    reindex_cont (f:=X) d.spatial.continuous u
  let R (t x : ℝ) := stretch (X t) • Flow.tangent (X t) (parameter (X t) (w t) x)
  have h : Continuous (family a b R) :=
    ((stretch_cont d).comp continuous_fst).smul
      (reindex_cont (f:=fun t => Flow.tangent (X t)) d.tan u)
  exact trace_next (X:=transport X w) (V:=R) (j:=0) e
    (fun t h => select_d d h (w t)) (trace_zero (V:=R) h)

theorem balanced_choice (d : Across a c b 0 X) :
    ∃ w, w a = 0 ∧ Continuous w ∧ Governs X 0 a b w ∧
      Balanced a b X (transport X w) := by
  obtain ⟨w,p,r,k⟩ := global_phase d 0
  have z := d.immersion
  exact ⟨w,r,p,k,fun _ q => same_set z q _,fun _ q => select_cycle z q _,
    fun _ q => select_speed z q _,transport_space z p,
    (fun s x => balancedVelocity 0 (X s) (parameter (X s) (w s) x)),new_time_cont z 0 p,k⟩

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.select_d
#print axioms MigrationGeometry.Carrier.ArcGauge.select_velocity
#print axioms MigrationGeometry.Carrier.ArcGauge.transported_time
#print axioms MigrationGeometry.Carrier.ArcGauge.phase_choice
#print axioms MigrationGeometry.Carrier.ArcGauge.global_phase
#print axioms MigrationGeometry.Carrier.ArcGauge.new_time_cont
#print axioms MigrationGeometry.Carrier.ArcGauge.balanced_choice
#print axioms MigrationGeometry.Carrier.ArcGauge.select_tangent
