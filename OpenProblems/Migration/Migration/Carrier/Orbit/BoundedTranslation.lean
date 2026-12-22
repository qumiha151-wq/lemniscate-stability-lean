import Migration.Carrier.Orbit.ExactBackground

/-! # The full physical displacement retains a bounded horizontal translation -/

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

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

theorem time_mass (l : a ≤ b) (h : Cap N j f M) : Mass N j f ((b-a)*M) := by
  obtain ⟨p,s,e,w⟩ := h
  have z := order_map (long_weight N).nn (incl a b) s
  have j₀ := (incl a b).opNorm_le_bound (sub_nonneg.mpr l) (incl_bound l)
  exact ⟨p,s,e,z.2.trans (mul_le_mul j₀ w (norm_nn (long_weight N).nn _ _) (sub_nonneg.mpr l))⟩

def duration (A B : ℝ) := (B-A)/clockFactor

theorem duration_nn (l : A ≤ B) : 0 ≤ duration A B :=
  div_nonneg (sub_nonneg.mpr l) clock_pos.le

include S in
theorem slow_mass (h : Cap N j f (M*(N:ℝ)⁻¹^2)) : Mass N j f (duration A B*M) := by
  have e : (b-a)*(M*(N:ℝ)⁻¹^2) = duration A B*M := by
    rw [duration,← S.clock.right,← S.clock.left,TwoModes.rate,PhaseLinear.speed]
    have k := clock_pos
    field_simp
  rw [← e]
  exact time_mass S.clock.le h

theorem unit_e (n : 0 < N) : (N:ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))

end

/-! ## Recover both coordinates of the horizontal displacement including its mean -/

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

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

theorem planar_size {y : Macro.Slot → Paths a b} {r : ℕ}
    (t : OrderSum (bandSize N) j (jets N r y) ∧ orderNorm (bandSize N) j (jets N r y) ≤ W) :
    ‖planeJet N r y τ x‖ ≤ 2*W := by
  have l (i : Bool) : |coord (planeJet N r y τ x) i| ≤ W := by
    rw [← plane_component τ x]
    have z := plane_bound i t
    exact (Complex.abs_re_le_norm _).trans ((value_bound τ x z.1).trans z.2)
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (l false) (l true))

include u v in
theorem uniform_plane (h : 0 ≤ C) {r : ℕ} (d : r ≤ 4) :
    ‖planeJet N r (solution S f).y τ x‖ ≤ 2*(C*W) := by
  have a₁ := coeff_sum N j f
  have t := (order_map (long_weight N).nn (incl a b) a₁).1
  have z := (S.right.proof.peak t).1 r d
  have e := mass_coeff S.positive u v
  have g := norm_nn (long_weight N).nn j (incl a b ∘ coeff N j f)
  have w := z.2.trans ((mul_le_of_le_one_left (mul_nonneg h g)
    (pow_le_one₀ S.pos.le (S.half.trans (show (1:ℝ)/2 ≤ 1 by norm_num)))).trans
    (mul_le_mul_of_nonneg_left e h))
  change ‖planeJet N r (S.right.sup.y (coeff N j f)) τ x‖ ≤ _
  rw [(S.right.proof.common a₁).1]
  exact planar_size τ x ⟨z.1,w⟩

include u in
theorem uniform_normal (h : 0 ≤ C) (l : 0 ≤ L) :
    ‖(((solution S f).V τ).v x : ℂ)‖ ≤ cost C L * M := by
  have z := channel_cap S (.inr (.inr 0)) h l u
  simp only [Complex.norm_real,Real.norm_eq_abs,Response.V,micro,Reconstruction.height,signal_eq]
  exact (Complex.abs_re_le_norm _).trans ((z.point (τ,x)).trans (one_mul _).le)

end

/-! ## Uniform bounds on slow and fast factors of the placement -/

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

structure Sizes (D : Background Y A B) (K : ℝ) : Prop where
  pos : 0 < K
  fast : ∀ x, ‖Modulation.P x‖ ≤ K ∧ ‖Modulation.Q x‖ ≤ K
  slow : ∀ p ∈ region (Icc A B) D.δ, p.1 ≠ 0 →
    ‖(sample Y p).z‖ ≤ K ∧ ‖(sample Y p).a‖ ≤ K ∧ ‖(sample Y p).f‖ ≤ K

theorem periodic_norm {U : ℝ → ℂ} (p : Function.Periodic U (2*π)) (c : Continuous U) :
    ∃ K : ℝ, ∀ x, ‖U x‖ ≤ K := by
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc 0 (0+2*π)) c.continuousOn
  refine ⟨K,fun x => ?_⟩
  obtain ⟨y,v,w⟩ := p.exists_mem_Ico period_pos x 0
  exact w.symm ▸ h y (Ico_subset_Icc_self v)

theorem sizes (D : Background Y A B) : ∃ K, Sizes D K := by
  obtain ⟨F,h⟩ := periodic_norm P_period P_smooth.continuous
  obtain ⟨G,l⟩ := periodic_norm Q_period Q_smooth.continuous
  let s := fun p : CellPoint => ((sample Y p).z,(sample Y p).a,(sample Y p).f)
  have r : Coefficient (Icc A B) D.δ s := by
    apply coefficient_mk isCompact_Icc
    · intro p hp
      have m := D.control.base.sample_smooth (p:=p) hp.2
      exact m.z.prodMk (m.a.prodMk m.f)
    exact fun e => (D.cycle.repeats e).comp (fun y => (y.z,y.a,y.f))
  obtain ⟨W,w,d⟩ := r.bound
  refine ⟨max W (max F G),w.trans_le (le_max_left _ _),fun x =>
    ⟨(h x).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (l x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩,?_⟩
  intro p hp z
  have f := (d p hp z).trans (le_max_left W (max F G))
  simpa only [s,Prod.norm_def,max_le_iff] using f

end

/-! ## Position identity separates the uncontrolled horizontal constant from positive derivatives -/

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

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

variable (h : 0 ≤ C) (l : 0 ≤ L) (d : Sizes D K)

def placedJet (p q z y y₁ y₂ v : ℂ) :=
  y + p / (drift:ℂ) * y₁ - q / (drift:ℂ) * y₂ + z * v

theorem physical_lift (f : Field a b) :
    let Z := (sample Y (point N τ x)).z
    let W := solution S f
    shift S f τ x = placedJet (Modulation.P x) (Modulation.Q x) Z
      (planeJet N 0 W.y τ x) (planeJet N 1 W.y τ x) (planeJet N 2 W.y τ x)
      (Carrier.N x * (((W.V τ).v x):ℂ)) := by
  intro Z W
  change Horizontal.lift W.U τ x + Modulation.Vertical.lift Y (N:ℝ)⁻¹ W.V τ x = _
  simp only [Horizontal.lift,liftU,Response.U,derivative W.le W.plane (r:=0) (by decide),
    Nat.reduceAdd,derivative W.le W.plane (r:=1) (by decide), horizontal_at,placedJet,
    Modulation.Vertical.lift,Modulation.Vertical.moving,Modulation.Vertical.dressed,mul_assoc]
  rfl

theorem placedJet_cost {p q z y y₁ y₂ v : ℂ} {E F G : ℝ}
    (e : ‖p‖ ≤ K) (s : ‖q‖ ≤ K) (w : ‖z‖ ≤ K)
    (b₀ : ‖y₁‖ ≤ E) (b₁ : ‖y₂‖ ≤ F) (b₂ : ‖v‖ ≤ G) :
    ‖placedJet p q z y y₁ y₂ v - y‖ ≤ K/drift*E + K/drift*F + K*G := by
  have k := (norm_nonneg _).trans e
  have r := drift_pos
  rw [placedJet,add_sub_right_comm,sub_right_comm,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg r.le]
    exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right e r.le) b₀ (norm_nonneg _) (by positivity))
      (mul_le_mul (div_le_div_of_nonneg_right s r.le) b₁ (norm_nonneg _) (by positivity))
  rw [norm_mul]
  exact mul_le_mul w b₂ (norm_nonneg _) k

end

/-! ## Uniform microscopic translation bounds and a sharper estimate away from the zero derivative -/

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

variable {R : Section a b} 

variable {t : ℝ} (τ : Icc a b) (x : ℝ)

variable {W : ℝ} (u : Cap N j f M) (v : Mass N j f W)

variable (h : 0 ≤ C) (l : 0 ≤ L) (d : Sizes D K)

theorem norm_coords {y : ℂ} (p : ∀ i, |coord y i| ≤ W) : ‖y‖ ≤ 2*W := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (p false) (p true))

include h l u in
theorem slope_bounds :
    ‖planeJet N 1 (solution S f).y τ x‖ ≤ 2*((N:ℝ)*(cost C L*M)) ∧
    ‖planeJet N 2 (solution S f).y τ x‖ ≤ 2*(cost C L*M) := by
  constructor
  · apply norm_coords
    intro i
    rw [← plane_component τ x]
    exact (Complex.abs_re_le_norm _).trans ((channel_cap S (.inl (0,i)) h l u).point (τ,x))
  apply norm_coords
  intro i
  rw [← plane_component τ x]
  exact (Complex.abs_re_le_norm _).trans
    (((channel_cap S (.inl (1,i)) h l u).point (τ,x)).trans (one_mul _).le)

def slopeCost (K C L : ℝ) := (K/drift*4+K)*cost C L

theorem slopeCost_nn (k : 0 ≤ K) (c : 0 ≤ C) (e : 0 ≤ L) : 0 ≤ slopeCost K C L :=
  have := drift_pos
  have := cost_nn c e
  by unfold slopeCost; positivity

include h l u d in
theorem shift_remainder :
    ‖shift S f τ x - planeJet N 0 (solution S f).y τ x‖ ≤ slopeCost K C L*((N:ℝ)*M) := by
  have n := S.positive
  have z := (d.slow _ (in_region S x τ) (show (N:ℝ)⁻¹ ≠ 0 by positivity)).1
  have y := d.fast x
  have p := slope_bounds S τ x u h l
  have g : ‖Carrier.N x * (((solution S f).V τ).v x : ℂ)‖ ≤ cost C L*M := by
    rw [norm_mul,N_norm,one_mul]
    exact uniform_normal S τ x u h l
  have l₀ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have t := le_mul_of_one_le_left (mul_nonneg (cost_nn h l) u.nn) l₀
  rw [physical_lift S τ x]
  refine (placedJet_cost y.1 y.2 z p.1 (p.2.trans (mul_le_mul_of_nonneg_left t
    (show (0:ℝ) ≤ 2 by norm_num))) (g.trans t)).trans ?_
  exact le_of_eq (by unfold slopeCost; ring)

include h l u d v in
theorem shift_bound :
    ‖shift S f τ x‖ ≤ slopeCost K C L*((N:ℝ)*M) + 2*(C*W) :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (shift_remainder S τ x u h l d)
    (uniform_plane (r:=0) S τ x u v h (by decide)))

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.time_mass
#print axioms MigrationGeometry.Carrier.Orbit.slow_mass
#print axioms MigrationGeometry.Carrier.Orbit.unit_e
#print axioms MigrationGeometry.Carrier.Orbit.uniform_plane
#print axioms MigrationGeometry.Carrier.Orbit.uniform_normal
#print axioms MigrationGeometry.Carrier.Orbit.sizes
#print axioms MigrationGeometry.Carrier.Orbit.physical_lift
#print axioms MigrationGeometry.Carrier.Orbit.placedJet_cost
#print axioms MigrationGeometry.Carrier.Orbit.slope_bounds
#print axioms MigrationGeometry.Carrier.Orbit.shift_remainder
#print axioms MigrationGeometry.Carrier.Orbit.shift_bound
