import LengthGrowth.LongChords.ZeroEndpointErrors

/-! # A uniform error bound on every band of positive scales -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

theorem push_add (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (a : Continuous V) (b : Continuous Z) (i : Continuous F₁) (j : Continuous F₂) (m h) :
    total (push k d m f g h (fun x => V x+F₁ x) (fun x => Z x+F₂ x))=
    total (push k d m f g h V Z)+total (push k d m f g h F₁ F₂) := by
  rw [←total_add (cpush l e p q a b m h) (cpush l e p q i j m h)]
  congr 1
  funext x
  unfold push secant
  ring

theorem push_scaled (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (a : Continuous V) (b : Continuous Z) (m h β) :
    total (push k d m f g h (fun x => β*V x) (fun x => β*Z x))=
      β*(pair (force k d m f g h) (secant h V)+pair (force k d m g f h) (secant h Z)) := by
  let H := fun x => force k d m f g h x*secant h V x
  let J := fun x => force k d m g f h x*secant h Z x
  change _=β*(total H+total J)
  rw [←total_add (f:=H) (g:=J) ((cforce l e p q m h).mul (secant_cont a h))
    ((cforce l e q p m h).mul (secant_cont b h)),←total_scale]
  congr 1
  funext x
  unfold H J push secant
  ring

theorem components (u : Axis K ε m) (j : u.q=L) (β : ℝ) :
    (fun x => u.speed x*β)=fun x =>
      (slide (fun y => β*L y) u.X x+β*u.U₀ x)+ε*β*deriv u.U₁ x := by
  funext x
  rw [u.exact_velocity,slide,←j,(u.dx x).deriv]
  unfold Axis.tangent
  ring

def remainder (k d : ℝ) (u v : Axis K ε m) (h) :=
  pair (force k d m u.X v.X h) (secant h (deriv u.U₁))

def driftValue (k d : ℝ) (u v : Axis K ε m) (β h) :=
  change k d m u.X v.X (fun x => u.speed x*β) (fun x => v.speed x*β)
    (-total (fun x => β*u.drift x)) h

def regularValue (k d : ℝ) (u v : Axis K ε m) (β h) :=
  total (push k d m u.X v.X h (fun x => β*u.U₀ x) (fun x => β*v.U₀ x))

theorem split_velocity (l : 0<k) (e : 0<d) (u v : Axis K ε m) (z : v.q=u.q)
    (i : 0<h) (β) :
    driftValue k d u v β h=
      due k d m u.X v.X (fun x => β*u.drift x) h-
      pair (weight k d m u.X v.X h) (fun x => β*u.drift x)+regularValue k d u v β h+
        ε*β*(remainder k d u v h+remainder k d v u h) := by
  have p := loopX u
  have q := loopX v
  have c := loopQ u β
  have a : Continuous (slide (fun x => β*u.q x) u.X) := c.ct.mul p.cd
  have b : Continuous (slide (fun x => β*u.q x) v.X) := c.ct.mul q.cd
  have s : Continuous (fun x => β*u.U₀ x) := continuous_const.mul u.cU₀
  have t : Continuous (fun x => β*v.U₀ x) := continuous_const.mul v.cU₀
  have r := transport l e p q u.mass i c
    (L:=fun x => β*u.drift x) (continuous_const.mul u.continuous_drift) (drift_deriv u β)
  rw [driftValue,change,components u rfl,components v z,←r]
  erw [push_add l e p.ct q.ct (a.add s) (b.add t) (continuous_const.mul u.cU₁)
      (continuous_const.mul v.cU₁),push_add l e p.ct q.ct a b s t,
    push_scaled l e p.ct q.ct u.cU₁ v.cU₁]
  unfold remainder regularValue
  ring
end Cap

end

/-! ## A scale-integrated error controlled by the finite loss -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def overhead (k d a : ℝ) (u v : Axis K ε m) (β h) :=
  ε*β*(4/k*K*total (reserve u)+
    fluxConstant k d K a*(overlap u h+overlap v h))

def overheadCost (k d K a) := 4/k*K*K+fluxConstant k d K a*(bothCost K+bothCost K)

theorem positive_consts (l : 0<k) (e : 0<d) (p : 0≤K) (i : 0<a) :
    0≤fluxConstant k d K a ∧ 0≤bothCost K ∧ 0≤overheadCost k d K a := by
  unfold overheadCost fluxConstant bothCost limitU
  exact ⟨by positivity,by positivity,by positivity⟩

theorem overhead_ct (k d a) (u v : Axis K ε m) (β) : Continuous (overhead k d a u v β) :=
  continuous_const.mul (continuous_const.add (continuous_const.mul ((overlap_ct u).add (overlap_ct v))))

theorem overhead_nn (l : 0<k) (e : 0<d) (i : 0<a) (u v : Axis K ε m) (z : 0≤β) (h) :
    0≤overhead k d a u v β h := by
  have r := u.nonneg
  have p := u.scale
  have y : 0≤total (reserve u) := intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => reserve_nn _ _
  have x := overlap_nn u h
  have w := overlap_nn v h
  have c := (positive_consts l e r i).1
  unfold overhead
  positivity

theorem overhead_bound (l : 0<k) (e : 0<d) (i : 0<a) (u v : Axis K ε m)
    (y : v.cost=u.cost) (z : 0≤β) (o : β+β*u.cost≤D) :
    total (overhead k d a u v β)≤ε*(overheadCost k d K a*D) := by
  have p := u.scale
  have b := u.nonneg
  obtain ⟨i₁,i₂,i₃⟩ := positive_consts l e b i
  have y₁ := overlap_bound u
  have y₂ := overlap_bound v
  rw [y] at y₂
  unfold overhead
  rw [total_scale]
  have t : Continuous (fun h => fluxConstant k d K a*(overlap u h+overlap v h)) :=
    continuous_const.mul ((overlap_ct u).add (overlap_ct v))
  rw [total_add (f:=fun _ => 4/k*K*total (reserve u)) continuous_const t,total_const,
    total_scale,total_add (overlap_ct u) (overlap_ct v)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (reserve_bound u) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add y₁ y₂) i₁)) (mul_nonneg p.le z)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o i₃) p.le)
  unfold overheadCost
  exact le_of_eq (by ring)

theorem point_error (l : 0<k) (e : 0<d) (i : 0<a) (u v : Axis K ε m)
    (y : v.g=u.g) (j : v.q=u.q) (z : 0≤β) (r : a≤h) :
    driftValue k d u v β h+pair (weight k d m u.X v.X h) (fun x => β*(u.g x*u.f x^2))-
      regularValue k d u v β h-due k d m u.X v.X (fun x => β*u.drift x) h≤
        overhead k d a u v β h := by
  have p := u.scale
  have x := loss_error l e (i.trans_le r) u v z
  have c : remainder k d u v h≤fluxConstant k d K a*overlap u h :=
    (le_abs_self _).trans (error_est l e u v y i r)
  have f : remainder k d v u h≤fluxConstant k d K a*overlap v h :=
    (le_abs_self _).trans (error_est l e v u y.symm i r)
  rw [split_velocity l e u v j (i.trans_le r),overhead]
  linarith only [x,mul_le_mul_of_nonneg_left (add_le_add c f) (mul_nonneg p.le z)]
end Cap

end

/-! ## Uniform error at each finite clock time -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

namespace Finite
variable (z₂ : Cohort ps c)

theorem reads (n s) (i : s∈unitSeg) (J : Projection) :
    z₂.X J n s=(frameAt z₂ J n s i).X ∧ z₂.U J n s=(frameAt z₂ J n s i).speed := by
  have r := slice (z₂.smooth n) (z₂.base n) (z₂.small n) J ((ps n).within i)
  exact ⟨r.curve,r.velocity⟩

theorem budget (n s) (i : s∈unitSeg) :
    (ps n).alpha s+(ps n).alpha s*(frameAt z₂ first n s i).cost≤T+M^2 := by
  rw [Angular.frame_cost,time_budget]
  exact (ps n).span_up

def fee (k d : ℝ) (n : ℕ) (s) :=
  due k d (sampleMass (ps n) s) (z₂.X first n s) (z₂.X second n s)
    (pressure (z₂.smooth n) s)

theorem point (l : 0<k) (e : 0<d) (i : 0<a) (n : ℕ) (p : s∈unitSeg) (r : a≤h) :
    derivative z₂ k d n s h+loss z₂ k d n s h-action z₂ k d n s h-fee z₂ k d n s h ≤
      overhead k d a (frameAt z₂ first n s p) (frameAt z₂ second n s p) ((ps n).alpha s) h := by
  obtain ⟨f,v⟩ := reads z₂ _ _ p first
  obtain ⟨g,w⟩ := reads z₂ _ _ p second
  unfold derivative update motion loss test action fee
  rw [f,g,v,w,loss_eq (z₂.smooth n),finite_eq z₂ first n p,finite_eq z₂ second n p]
  exact point_error l e i (frameAt z₂ first n s p) (frameAt z₂ second n s p) rfl rfl
    ((ps n).speed_bounds s).1 r

theorem fee_data (l : 0<k) (e : 0<d) (r₀ : Band a b) (n : ℕ) (p : s∈unitSeg) :
    ContinuousOn (fee z₂ k d n s) (Ioi 0) ∧
    logInt a b (fee z₂ k d n s)=boundary z₂ k d n s b-boundary z₂ k d n s a := by
  obtain ⟨f,_⟩ := reads z₂ _ _ p first
  obtain ⟨g,_⟩ := reads z₂ _ _ p second
  have x := loopX (frameAt z₂ first n s p)
  have y := loopX (frameAt z₂ second n s p)
  have q := continuousOn_univ.mp (slice_ct (pressure_ct (z₂.smooth n)) p)
  unfold fee boundary
  rw [f,g]
  exact ⟨cdue l e x y (mass_pos _ _) q,
    log_primitive l e x y (mass_pos _ _) q r₀.pos r₀.ord⟩

def errorCap (T M c k d a : ℝ) := overheadCost k d (limitSize c M) a*(T+M^2)/a

theorem band_error (l : 0<k) (e : 0<d) (r₀ : Band a b) (y : b≤1)
    (n : ℕ) (p : s∈unitSeg) :
    logInt a b (derivative z₂ k d n s)+logInt a b (loss z₂ k d n s)-
      logInt a b (action z₂ k d n s) ≤
        boundary z₂ k d n s b-boundary z₂ k d n s a+scale (k₁ n)*errorCap T M c k d a := by
  let u := frameAt z₂ first n s p
  let v := frameAt z₂ second n s p
  have z := ((ps n).speed_bounds s).1
  have i : ContinuousOn (derivative z₂ k d n s) (Ioi 0) :=
    slice_ct ((actual_run z₂ n).updates l e) p
  have j := slice_ct (loss_ct z₂ l e n) p
  have w := slice_ct (action_ct z₂ l e n) p
  obtain ⟨g,c₁⟩ := fee_data z₂ l e r₀ n p
  have t := r₀.upper_total y (((i.add j).sub w).sub g)
    (overhead_ct k d a u v _) (overhead_nn l e r₀.pos u v z)
    (fun h r => point z₂ l e r₀.pos n p r.1)
  have s₁ := t.trans (div_le_div_of_nonneg_right
    (overhead_bound l e r₀.pos u v rfl z (budget z₂ n s p)) r₀.pos.le)
  erw [r₀.sub ((i.add j).sub w) g,r₀.sub (i.add j) w,r₀.add i j,c₁] at s₁
  unfold errorCap
  rw [←mul_div_assoc]
  linarith only [s₁]
end Finite
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.split_velocity
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.point_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.overhead_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Finite.band_error
