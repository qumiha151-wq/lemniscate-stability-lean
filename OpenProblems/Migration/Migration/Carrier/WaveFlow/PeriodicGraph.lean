import Migration.Carrier.WaveFlow.GraphPolynomial

/-! # A global periodic graph with the elastic normal law and prescribed height -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Graph

def speed (p q r s : ℝ) :=
  -s/(1+p^2)^2 + 10*p*q*r/(1+p^2)^3 + (5/2-15*p^2)*q^3/(1+p^2)^4

theorem speed_identity (a p q r s H : ℝ)
    (h : (1+a^2*p^2)^4 * H = RHS (a^2) p q r s) :
    a * (a^2*H - s) = speed (a*p) (a*q) (a*r) (a*s) := by
  rw [speed,mul_pow]
  apply (mul_left_cancel₀ (by positivity : (1+a^2*p^2)^4 ≠ 0))
  rw [mul_left_comm, mul_sub, mul_left_comm _ (a^2), h, RHS]
  field_simp
  ring

theorem satisfied {H : Waves} (e : H = source z H) (x : ℝ) (ht : 0 ≤ t) :
    (1+z*(jet 1 t x (path z H))^2)^4 * view t x H =
      RHS z (jet 1 t x (path z H)) (jet 2 t x (path z H))
        (jet 3 t x (path z H)) (jet 4 t x (path z H)) := by
  have h := congrArg (view t x) e
  simp only [source,poly_value,shape,Law.view_shape _ _ _ _ _ _ ht] at h
  unfold path
  linear_combination h

def shift (H : Waves) := -view 0 0 (Law.beam.run H)

def height (a : ℝ) (H : Waves) (t x : ℝ) :=
  a * view t x (path (a^2) H) + a^3 * shift H

theorem height_start (a : ℝ) (H : Waves) (x : ℝ) :
    height a H 0 x = a * initialShape x := by
  rw [height,path,Law.profile_start,shift]
  ring

theorem height_space (a : ℝ) (H : Waves) (t x : ℝ) (hj : 0<j) :
    iteratedDeriv j (height a H t) x = a * jet j t x (path (a^2) H) := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    rw [iteratedDeriv_succ]
    by_cases b : j = 0
    · subst j
      rw [iteratedDeriv_zero]
      exact (((jet_deriv 0 t x (path (a^2) H)).const_mul a).add_const _).deriv
    rw [show iteratedDeriv j (height a H t) = fun y => a * jet j t y (path (a^2) H)
      from funext fun y => ih y (Nat.pos_of_ne_zero b)]
    exact ((jet_deriv j t x (path (a^2) H)).const_mul a).deriv

theorem equation {H : Waves} (e : H = source (a^2) H) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => height a H s x)
      (speed (iteratedDeriv 1 (height a H t) x) (iteratedDeriv 2 (height a H t) x)
        (iteratedDeriv 3 (height a H t) x) (iteratedDeriv 4 (height a H t) x)) t := by
  rw [height_space _ _ _ _ (by decide : 0<1),height_space _ _ _ _ (by decide : 0<2),
    height_space _ _ _ _ (by decide : 0<3),height_space _ _ _ _ (by decide : 0<4)]
  apply (((Law.beam.profile_time (by decide) (a^2) H 0 x ht).const_mul a).add_const
    (a^3 * shift H)).congr_deriv
  rw [show Law.beam.sign = 1 by rfl,one_mul]
  exact speed_identity _ _ _ _ _ _ (satisfied e x ht.le)

end Graph

end

/-! ## Flux form and geometric sign of the graph equation -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Graph

def flux (p q r : ℝ) := -r/(1+p^2)^2 + 3*p*q^2/(1+p^2)^3
def bend (p q : ℝ) := q^3 / (2*(1+p^2)^4)

variable {p q r s : ℝ → ℝ}

theorem flux_deriv (h : HasDerivAt p (q x) x) (i : HasDerivAt q (r x) x)
    (k : HasDerivAt r (s x) x) :
    HasDerivAt (fun y => flux (p y) (q y) (r y))
      (speed (p x) (q x) (r x) (s x) + bend (p x) (q x)) x := by
  have D := (h.pow 2).const_add (1:ℝ)
  apply ((k.neg.div (D.pow 2) (by simp only [Pi.pow_apply]; positivity)).add
    (((h.const_mul 3).mul (i.pow 2)).div (D.pow 3) (by simp only [Pi.pow_apply]; positivity))).congr_deriv
  unfold speed bend
  norm_num
  field_simp
  ring

theorem flux_split (h : ∀ y, HasDerivAt p (q y) y) (i : ∀ y, HasDerivAt q (r y) y) :
    deriv (fun y => (1-1/(1+p y^2)^2)*q y) =
      fun y => flux (p y) (q y) (r y) + r y + p y*q y^2/(1+p y^2)^3 := by
  funext y
  have D := ((h y).pow 2).const_add (1:ℝ)
  have d := ((hasDerivAt_const y (1:ℝ)).div (D.pow 2) (by simp only [Pi.pow_apply]; positivity)).const_sub (1:ℝ)
  apply ((d.mul (i y)).congr_deriv _).deriv
  unfold flux
  norm_num
  field_simp
  ring

theorem divergence (h : ∀ y, HasDerivAt p (q y) y) (i : ∀ y, HasDerivAt q (r y) y)
    (k : HasDerivAt r (s x) x) :
    speed (p x) (q x) (r x) (s x) + s x =
      deriv (deriv (fun y => (1-1/(1+p y^2)^2)*q y)) x -
      deriv (fun y => p y*q y^2/(1+p y^2)^3) x - bend (p x) (q x) := by
  rw [flux_split h i]
  have g := ((h x).mul ((i x).pow 2)).div
    ((((h x).pow 2).const_add (1:ℝ)).pow 3) (by simp only [Pi.pow_apply]; positivity)
  erw [(((flux_deriv (h x) (i x) k).add k).add g).deriv,g.deriv]
  ring

def stretch (p : ℝ) := Real.sqrt (1+p^2)
def curvature (p q : ℝ) := q/(stretch p)^3

theorem stretch_sq (p : ℝ) : stretch p ^ 2 = 1+p^2 :=
  Real.sq_sqrt (by positivity)

theorem stretch_pos (p : ℝ) : 0 < stretch p :=
  Real.sqrt_pos.mpr (by positivity)

theorem curvature_flux (h : HasDerivAt p (q x) x) (i : HasDerivAt q (r x) x) :
    -(deriv (fun y => curvature (p y) (q y)) x / stretch (p x)) =
      flux (p x) (q x) (r x) := by
  have d : HasDerivAt (fun y => stretch (p y)) (p x*q x / stretch (p x)) x := by
    apply (((h.pow 2).const_add (1:ℝ)).sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv
    rw [stretch]
    norm_num
    ring
  have b := stretch_pos (p x)
  unfold curvature flux
  erw [(i.div (d.pow 3) (by simp only [Pi.pow_apply]; positivity)).deriv,←stretch_sq]
  norm_num
  field_simp
  ring

theorem curvature_law (h : ∀ y, HasDerivAt p (q y) y)
    (i : ∀ y, HasDerivAt q (r y) y) (k : HasDerivAt r (s x) x) :
    speed (p x) (q x) (r x) (s x) / stretch (p x) =
      -(deriv (fun y => deriv (fun w => curvature (p w) (q w)) y / stretch (p y)) x /
        stretch (p x) + curvature (p x) (q x)^3 / 2) := by
  have eq : (fun y => deriv (fun w => curvature (p w) (q w)) y / stretch (p y)) =
      fun y => -flux (p y) (q y) (r y) :=
    funext fun y => neg_eq_iff_eq_neg.mp (curvature_flux (h y) (i y))
  erw [eq,(flux_deriv (h x) (i x) k).neg.deriv]
  unfold bend curvature
  rw [←stretch_sq]
  have b := stretch_pos (p x)
  field_simp
  ring

end Graph

end

/-! ## Small periodic data, free elastic motion and the displacement at infinity -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Graph

/-- The graph equation is imposed at every positive time and the initial
condition uses the same horizontal coordinate as the prescribed wave. -/
structure Motion (a : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  start : ∀ x, v 0 x = a*initialShape x
  period : ∀ t, Function.Periodic (v t) (2*π)
  joint : ∀ j, Continuous (fun y : ℝ × ℝ => iteratedDeriv j (v y.1) y.2)
  spatial : ∀ j t x, HasDerivAt (iteratedDeriv j (v t)) (iteratedDeriv (j+1) (v t) x) x
  law : ∀ t, 0<t → ∀ x, HasDerivAt (fun s => v s x)
    (speed (iteratedDeriv 1 (v t) x) (iteratedDeriv 2 (v t) x)
      (iteratedDeriv 3 (v t) x) (iteratedDeriv 4 (v t) x)) t

variable {H : Waves}

theorem motion (e : H = source (a^2) H) : Motion a (height a H) where
  start := height_start _ _
  period t x := by
    unfold height
    rw [show view t (x+2*π) (path (a^2) H) = view t x (path (a^2) H) from
      jet_period 0 _ _ x]
  joint j := by
    rcases j with _|j
    · simp only [iteratedDeriv_zero]
      exact (continuous_const.mul (joint_jet 0 (path (a^2) H))).add continuous_const
    simp only [height_space _ _ _ _ (Nat.succ_pos j)]
    exact continuous_const.mul (joint_jet (j+1) (path (a^2) H))
  spatial j t x := by
    rcases j with _|j
    · rw [iteratedDeriv_zero,height_space _ _ _ _ (Nat.succ_pos _)]
      exact ((jet_deriv 0 t x _).const_mul a).add_const _
    rw [show iteratedDeriv (j+1) (height a H t) =
      fun y => a * jet (j+1) t y (path (a^2) H) from
        funext fun y => height_space a H t y (Nat.succ_pos _),
      height_space _ _ _ _ (Nat.succ_pos _)]
    exact (jet_deriv (j+1) t x _).const_mul a
  law _ ht x := equation e x ht

theorem Motion.normal {v : ℝ → ℝ → ℝ} (m : Motion a v) (ht : 0<t) (x : ℝ) :
    let p := iteratedDeriv 1 (v t)
    let q := iteratedDeriv 2 (v t)
    let k := fun y => curvature (p y) (q y)
    deriv (fun s => v s x) t / stretch (p x) =
      -(deriv (fun y => deriv k y / stretch (p y)) x / stretch (p x) + k x ^ 3 / 2) := by
  rw [(m.law t ht x).deriv]
  exact curvature_law (m.spatial 1 t) (m.spatial 2 t) (m.spatial 3 t x)

theorem Motion.conservative {v : ℝ → ℝ → ℝ} (m : Motion a v) (ht : 0<t) (x : ℝ) :
    let p := iteratedDeriv 1 (v t)
    let q := iteratedDeriv 2 (v t)
    deriv (fun s => v s x) t + iteratedDeriv 4 (v t) x =
      deriv (deriv (fun y => (1-1/(1+p y^2)^2)*q y)) x -
      deriv (fun y => p y*q y^2/(1+p y^2)^3) x - bend (p x) (q x) := by
  rw [(m.law t ht x).deriv]
  exact divergence (m.spatial 1 t) (m.spatial 2 t) (m.spatial 3 t x)

theorem height_limit (a : ℝ) (H : Waves) (x : ℝ) :
    Tendsto (fun t => height a H t x) atTop (𝓝 (a^3 * shift H)) := by
  simpa only [height,view,mul_zero,zero_add] using
    ((jet_limit (path (a^2) H) 0 x).const_mul a).add_const (a^3*shift H)

theorem small_data :
    ∃ H : ℝ → Waves, H 0 = source 0 0 ∧ ContDiffAt ℝ ω H 0 ∧
      ∀ᶠ a in 𝓝 (0:ℝ), Motion a (height a (H (a^2))) := by
  obtain ⟨H,i,d,e⟩ := branch
  have h : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0)] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  exact ⟨H,i,d,(h.eventually e).mono fun _ b => motion b⟩

end Graph

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.height_start
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.height_space
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.equation
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.divergence
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.curvature_law
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.small_data
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.Motion.normal
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.Motion.conservative
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.height_limit
