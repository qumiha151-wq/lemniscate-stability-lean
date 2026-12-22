import Migration.Carrier.Orbit.CoupledEquation

/-! # An exact long-period moving background for the original geometric normal law -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

theorem horizontal_period (W : Response N a b j) (n : 0 < N) (r : ℕ) (t : ℝ) :
    Function.Periodic (Reconstruction.horizontal N W.le W.y r t) ((N:ℝ)*(2*π)) := by
  intro x
  simp only [Reconstruction.horizontal,signal_cycle W.le n _ t x]

theorem lift_period (W : Response N a b j) (n : 0 < N) (t : ℝ) :
    Function.Periodic (Horizontal.lift W.U t) ((N:ℝ)*(2*π)) := by
  intro x
  simp only [Horizontal.lift,liftU,Response.U,derivative W.le W.plane (r:=0) (by decide),
    Nat.reduceAdd,derivative W.le W.plane (r:=1) (by decide),
    horizontal_period W n _ t x,P_period.int_mul N x,Q_period.int_mul N x]

theorem normal_period (W : Response N a b j) (n : 0 < N) (r : Modulation.Cyclic Y) (t : ℝ) :
    Function.Periodic (Modulation.Vertical.lift Y (N:ℝ)⁻¹ W.V t) ((N:ℝ)*(2*π)) := by
  intro x
  have l : (N:ℝ)⁻¹*(x+N*(2*π)) = (N:ℝ)⁻¹*x+2*π := by
    rw [mul_add,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  simp only [Modulation.Vertical.lift,Modulation.Vertical.moving,Modulation.Vertical.dressed,Modulation.Vertical.amplitude,
    l,r.spatial _ _,Carrier.N,T_period.int_mul N x,W.V_periodic n t x]

theorem shift_period (f : Field a b) (t : ℝ) :
    Function.Periodic (shift S f t) ((N:ℝ)*(2*π)) :=
  (lift_period (solution S f) S.positive t).add
    (normal_period (solution S f) S.positive D.cycle t)

theorem track_period (n : 0 < N) (r : Modulation.Cyclic Y) (t : ℝ) :
    Function.Periodic (track Y (N:ℝ)⁻¹ t) ((N:ℝ)*(2*π)) := by
  have h := r.closed (show 0 < N.toNat by omega) t
  have e : (N.toNat:ℝ) = (N:ℝ) := by exact_mod_cast Int.toNat_of_nonneg n.le
  rwa [e] at h

end

/-! ## Interpreting any solution pair as a curve with vanishing geometric normal defect -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

structure Motion (N : ℤ) (a b : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  closed : ∀ t ∈ Ioo a b, Function.Periodic (X t) ((N:ℝ)*(2*π))
  space : ∀ t ∈ Ioo a b, ContDiff ℝ 4 (X t)
  time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t

structure OrbitLaw (N : ℤ) (a b : ℝ) (X : ℝ → ℝ → ℂ) : Prop extends Motion N a b X where
  regular : ∀ t ∈ Ioo a b, ∀ x, deriv (X t) x ≠ 0
  free : ∀ t ∈ Ioo a b, ∀ x, normalDefect X t x = 0

variable {X H : ℝ → ℝ → ℂ} (k : Bool)

theorem Motion.add (v : Motion N a b X) (w : Motion N a b H) : Motion N a b (X+H) where
  closed t h := (v.closed t h).add (w.closed t h)
  space t h := (v.space t h).add (w.space t h)
  time t h x := (v.time t h x).add (w.time t h x)

theorem Motion.fields (v : Motion N a b X) (w : Motion N a b H) (u : t ∈ Ioo a b) (x : ℝ) :
    Modulation.fields (X+H) t x = Modulation.fields X t x + Modulation.fields H t x :=
  Fourth.fields_add (v.space t u) (w.space t u) (v.time t u x) (w.time t u x)

include S in
theorem track_motion : Motion N a b (track Y (N:ℝ)⁻¹) where
  closed t _ := track_period S.positive D.cycle t
  space _ h := Fourth.finite (smooth_slice (D.control.base.track_smooth
    (S.range (Ioo_subset_Icc_self h)))) 4
  time _ h x := (time_slice (D.control.base.track_smooth
    (S.range (Ioo_subset_Icc_self h)) x)).differentiableAt

theorem shift_motion (f : Field a b) : Motion N a b (shift S f) where
  closed t _ := shift_period S f t
  space _ h := (shift_regular S f h 0).1
  time _ h x := (shift_regular S f h x).2

def curve (S : Solver D N a b j C L J) (H : ℝ → ℝ → ℂ) (f : Field a b) :=
  track Y (N:ℝ)⁻¹ + H + shift S f

def Realizes (R : Section a b) (H : ℝ → ℝ → ℂ) (k : Bool) : Prop :=
  ∀ τ : Icc a b, (τ:ℝ) ∈ Ioo a b → ∀ x, Modulation.fields H τ x = R k (τ,x)

theorem curve_fields (P : Pair a b) (u : Motion N a b H) (w : Realizes R H k)
    (h : (τ:ℝ) ∈ Ioo a b) :
    fields (curve S H (P k)) τ x = total S R P k (τ,x) := by
  have n := S.positive
  rw [curve,((track_motion S).add u).fields (shift_motion S _) h,
    (track_motion S).fields u h,w τ h,actual_trace S P k τ x h,
    D.control.base.track_fields D.follows (by positivity) (S.range τ.property)]
  rfl

end

/-! ## A solved polynomial pair gives an actual normal evolution at finite regularity -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

variable {H : ℝ → ℝ → ℂ} (k : Bool)

theorem physical_at (u : Motion N a b H) (w : Realizes R H k) (e : equation S R P = 0)
    (z : Safe Y N (total S R P)) (v : t ∈ Ioo a b) :
    deriv (curve S H (P k) t) x ≠ 0 ∧ normalDefect (curve S H (P k)) t x = 0 := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self v⟩
  let p := point N t x
  let X := curve S H (P k)
  have b₀ : fields X t x = total S R P k (τ,x) := curve_fields S τ x k P u w v
  have g : frame (X t) x = (total S R P k (τ,x)).1 := congrArg Prod.fst b₀
  have f : Modulation.factor Y p ≠ 0 := D.control.full D.cycle (in_region S x τ)
  have j : ‖(sample Y p).z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (D.control.base.regular _ (S.range τ.property) _)
  have d : ContDiff ℝ 4 (X t) := (((track_motion S).add u).add (shift_motion S (P k))).space t v
  have c : ‖(frame (X t) x - Modulation.factor Y p) * (Modulation.factor Y p)⁻¹‖ ≤ 1/18 := by
    rw [g]
    exact z k (τ,x)
  obtain ⟨l,h⟩ := Wiener.Polynomial.geometric (X:=X) (τ:=t) d f j c
  constructor
  · intro a
    apply l
    rw [frame,show deriv (X t) x = 0 from a,zero_mul]
  apply h.mp
  rw [b₀]
  have m := congrArg (fun W : Pair _ _ => (W k (τ,x)).re) e
  exact m

theorem physical_solution (u : Motion N a b H) (w : Realizes R H k) (e : equation S R P = 0)
    (z : Safe Y N (total S R P)) : OrbitLaw N a b (curve S H (P k)) where
  toMotion := ((track_motion S).add u).add (shift_motion S _)
  regular _ v x := (physical_at S x k u w e z v).1
  free _ v x := (physical_at S x k u w e z v).2

end

/-! ## An exact periodic background at each sufficiently large winding number -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

variable {H : ℝ → ℝ → ℂ} (k : Bool)

theorem no_motion (N : ℤ) (a b : ℝ) : Motion N a b 0 where
  closed _ _ _ := rfl
  space _ _ := contDiff_const
  time _ _ _ := differentiableAt_const _

theorem no_layer (k : Bool) : Realizes (0 : Section a b) 0 k := by
  intro τ _ x
  have h : frame 0 = 0 := by funext y; simp [frame]
  simp [fields,h,dt]

theorem moving_orbit (D : Background Y A B) (j : ℕ) :
    ∃ C L J M : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ M ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
      ∃ (S : Solver D N a b j C L J) (f : Field a b), Cap N j f (M*(N:ℝ)⁻¹^2) ∧
        OrbitLaw N a b (track Y (N:ℝ)⁻¹ + shift S f) := by
  obtain ⟨C,L,J,M,h,v,c,u,r⟩ := solve_background D j
  refine ⟨C,L,J,M,h,v,c,u,?_⟩
  filter_upwards [r] with N w
  refine ⟨w.1,?_⟩
  intro a b g
  obtain ⟨S,P,p,_,e,z⟩ := w.2 g
  have t := physical_solution S false (no_motion N a b) (no_layer false) e z
  rw [curve,add_zero] at t
  exact ⟨S,P false,p.base.enlarge (le_of_eq (by ring)),t⟩

theorem exact_background {ε : ℝ} (s : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    ∃ D : Background Y A B, ∀ j, ∃ C L J M : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ M ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
      ∃ (S : Solver D N a b j C L J) (u : Field a b), Cap N j u (M*(N:ℝ)⁻¹^2) ∧
        OrbitLaw N a b (track Y (N:ℝ)⁻¹ + shift S u) := by
  obtain ⟨D⟩ := prepare s l h p f
  exact ⟨D,moving_orbit D⟩

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.shift_period
#print axioms MigrationGeometry.Carrier.Orbit.track_period
#print axioms MigrationGeometry.Carrier.Orbit.track_motion
#print axioms MigrationGeometry.Carrier.Orbit.curve_fields
#print axioms MigrationGeometry.Carrier.Orbit.physical_solution
#print axioms MigrationGeometry.Carrier.Orbit.moving_orbit
#print axioms MigrationGeometry.Carrier.Orbit.exact_background
