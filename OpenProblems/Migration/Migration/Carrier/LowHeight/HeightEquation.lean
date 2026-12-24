import Migration.Carrier.LowHeight.DrivenResponse

/-! # Differentiate the low height solution and recover the exact first equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

theorem reflect (h : ∀ η, Parity σ (U η)) (t : ℝ) : Parity σ (invert U t) := by
  constructor
  · intro q
    simp only [invert,(h _).per q]
  intro q
  simp only [invert,(h _).flip q,inverse_scale]

theorem spatial (h : ∀ q, Integrable (fun η => U η q))
    (g : Profile σ X A V) (i : Integrable X)
    (e : ∀ η q, HasDerivAt (U η) (V η q) q) (t q : ℝ) :
    HasDerivAt (invert U t) (invert V t q) q := by
  have m := profile_trace g i
  have z := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s η => kernel (-t) η*U η s)
    (F':=fun s η => kernel (-t) η*V η s)
    (x₀:=q) (s:=univ) univ_mem
    (Eventually.of_forall fun s => (kernel_integrable (h s) (-t)).aestronglyMeasurable)
    (kernel_integrable (h q) (-t)) (kernel_integrable (m.int q) (-t)).aestronglyMeasurable
    (Eventually.of_forall fun η s _ => by rw [norm_mul,kernel_norm,one_mul]; exact g.bound η s)
    (i.const_mul A) (Eventually.of_forall fun η s _ => (e η s).const_mul _)
  exact z.2.const_mul _

def tick (P : Source → ℝ → ℝ → ℂ) (u : Source) (η q : ℝ) :=
  frequency η * P u η q

theorem Channel.tick_bound (h : Channel σ X K P) (a : 0≤A)
    (r : ∀ η, (1+|η|)*X η ≤ A*Y η) :
    Channel σ Y (A*K) (tick P) := by
  refine ⟨mul_nonneg a h.size,fun u => ⟨?_,?_,?_⟩,?_⟩
  · exact (frequency_cont.comp continuous_fst).mul (h.profile u).joint
  · intro η
    have i := (h.profile u).parity η
    exact ⟨fun q => congrArg (frequency η*·) (i.per q),
      fun q => by simp only [tick,i.flip q,mul_left_comm]⟩
  · intro η q
    rw [tick,norm_mul]
    apply (mul_le_mul (frequency_upper η) ((h.profile u).bound η q) (norm_nonneg _) (by positivity)).trans
    calc
      _ = K*‖u‖*((1+|η|)*X η) := by ring
      _ ≤ K*‖u‖*(A*Y η) := mul_le_mul_of_nonneg_left (r η) (mul_nonneg h.size (norm_nonneg _))
      _ = _ := by ring
  intro z u v η q
  simp only [tick,h.map z u v η q]
  ring

theorem temporal (h : Channel σ X K P) (g : Channel σ Y A (tick P))
    (x : Integrable X) (y : Integrable Y) (u : Source) (t q : ℝ) :
    HasDerivAt (fun s => invert (P u) s q)
      (invert (tick P u) t q - 1/2*invert (P u) t q) t :=
  shifted_deriv ((h.trace x u).int q) ((g.trace y u).int q) t

end

/-! ## Control of the temporal and zeroth order terms in the height equation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

theorem slow_chain (n : 1≤N) (k : ℕ) (η : ℝ) :
    slow 0 k N η/μ η ≤ slow 0 k N η ∧ slow 0 k N η≤slow 1 k N η := by
  have p := (slow_pos n 0 k η).le
  exact ⟨div_le_self p (μ_ge_one η), by
    rw [slow_succ]; exact le_mul_of_one_le_right p (μ_ge_one η)⟩

def potential (P : Source → ℝ → ℝ → ℂ) (u : Source) (η q : ℝ) :=
  (frequency η+1)*P u η q

theorem height_tick (h : Channel σ (fun η => slow 0 k N η/μ η) A P) :
    Channel σ (slow 1 k N) A (tick P) := by
  have a (η : ℝ) : (1+|η|)*(slow 0 k N η/μ η)≤1*slow 1 k N η := by
    rw [←μ_sq,slow_succ]
    have p := (μ_pos η).ne'
    exact le_of_eq (by field_simp)
  simpa only [one_mul] using h.tick_bound zero_le_one a

theorem lower_order (n : 1≤N) (h : Channel σ (fun η => slow 0 k N η/μ η) A P) :
    Channel σ (slow 1 k N) (A+A) (potential P) := by
  have y := h.widen (Y:=slow 1 k N) (fun η => (slow_chain n k η).1.trans (slow_chain n k η).2)
  have e : potential P = fun u η q => tick P u η q + P u η q := by
    funext u η q; rw [potential,tick,add_mul,one_mul]
  rw [e]
  exact (height_tick h).add y

include b in
theorem lower_order_time (h : Channel σ (fun η => slow 0 k N η/μ η) A P)
    (u : Source) (t q : ℝ) :
    HasDerivAt (fun s => invert (P u) s q)
      (invert (potential P u) t q - invert (P u) t q - 1/2*invert (P u) t q) t := by
  have y := h.widen (Y:=slow 0 k N) (fun η => (slow_chain b.one k η).1)
  have g := height_tick h
  have e : potential P u = fun η q => tick P u η q + P u η q := by
    funext η q; rw [potential,tick,add_mul,one_mul]
  rw [e,invert_add g y (b.integral (by decide)) (b.integral (by decide)),add_sub_cancel_right]
  exact temporal y g (b.integral (by decide)) (b.integral (by decide)) u t q

end

/-! ## Reconstruct both spatial derivatives and the shifted time equation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

theorem Peak.integrable_bound (v : Peak δ (slow 0 k N) K U) (p : 0<δ) (n : 1≤N) :
    Profile 1 (slow 1 k N) (K*(1+1/δ)) U := by
  refine ⟨v.joint,v.parity,fun η q => (v.bound η q).trans ?_⟩
  have y := mul_nonneg v.size (slow_pos n 0 k η).le
  have h : δ≤R δ q := le_add_of_nonneg_left (abs_nonneg _)
  have r := (one_div_le_one_div_of_le p h).trans
    (le_mul_of_one_le_right (by positivity) (μ_ge_one η))
  rw [slow_succ]
  apply (mul_le_mul_of_nonneg_left (add_le_add_right r (μ η)) y).trans_eq
  ring

include b in
theorem driven_majorant :
    Channel 1 (slow 1 k N) (drivenCost J k B c N*(1+1/lower N)) (driven k N d l) := by
  obtain ⟨m,h,_⟩ := driven_data b
  have z := (coupling b true).1.size
  have i := b.cost_pos (A:=1) (S:=16) zero_le_one (by norm_num)
  have a : 0≤drivenCost J k B c N := add_nonneg (mul_nonneg i z) z
  have p := b.base.pos
  refine ⟨by positivity,fun u => ?_,m⟩
  rw [mul_right_comm]
  exact (h u).integrable_bound p b.one

def curvatureSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  driven k N d l u η q - potential (heightSpec k N d l) u η q

def height (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  invert (heightSpec k N d l u)

def gradient (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  invert (slopeSpec k N d l u)

def curvature (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  invert (curvatureSpec k N d l u)

include b in
theorem height_jet (u : Source) (t q : ℝ) :
    HasDerivAt (height k N d l u t) (gradient k N d l u t q) q ∧
    HasDerivAt (gradient k N d l u t) (curvature k N d l u t q) q ∧
    curvature k N d l u t q=invert (driven k N d l u) t q-
      invert (potential (heightSpec k N d l) u) t q := by
  obtain ⟨h,j⟩ := response b
  have y := h.widen (Y:=slow 0 k N) (fun η => (slow_chain b.one k η).1)
  have s (η : ℝ) := ((driven_data b).2.1 u).solves η
  have i := b.integral (ℓ:=0) (by decide)
  have r := b.integral (ℓ:=1) (by decide)
  have a := driven_majorant b
  have m := lower_order b.one h
  refine ⟨spatial (y.trace i u).int (j.profile u) i (fun η => (s η).dy) t q,?_,?_⟩
  · exact spatial (j.trace i u).int ((a.sub m).profile u) r (fun η => (s η).dz) t q
  exact inverse_sub ((a.trace r u).int q) ((m.trace r u).int q) t

end

/-! ## Exact low height equation and its two acceleration coordinates -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}

def smoothPart (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  couple k N d l true u η q - potential (heightSpec k N d l) u η q

def smoothCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  coupleCost J k B c N+(responseCost J k B c N+responseCost J k B c N)

theorem smoothCost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (smoothCost J k B c) := by
  have i := responseCost_log p J k c
  exact (coupleCost_log p J k c).add (i.add i)

include b in
theorem smooth_part :
    Channel 1 (slow 1 k N) (smoothCost J k B c N) (smoothPart k N d l) ∧
    ∀ u t q, (R (d t) q:ℂ)⁻¹ * invert (couple k N d l false u) t q+
      invert (smoothPart k N d l u) t q=curvature k N d l u t q := by
  have g := lower_order b.one (response b).1
  have i : Channel 1 (slow 1 k N) (coupleCost J k B c N) (couple k N d l true) :=
    (coupling b true).1
  have r := b.integral (ℓ:=1) (by decide)
  refine ⟨i.sub g,fun u t q => ?_⟩
  rw [(height_jet b u t q).2.2,(driven_data b).2.2 u t q,add_sub_assoc]
  exact congrArg (_+·) (inverse_sub ((i.trace r u).int q) ((g.trace r u).int q) t)

include b in
theorem height_equation (u : Source) (t q : ℝ) :
    HasDerivAt (fun s => height k N d l u s q)
      (force (lowerBand k N) d u .G t q -
       (curvature k N d l u t q + height k N d l u t q - 2*(d t:ℂ)*(ground k N d u t).val .r q) -
       1/2 * height k N d l u t q) t := by
  have m := lower_order_time b (response b).1 u t q
  rw [(height_jet b u t q).2.2,(driven_data b).2.2 u t q,height_forcing b]
  unfold height
  convert m using 1
  ring

include b in
theorem height_symmetry (u : Source) (t : ℝ) :
    Parity 1 (height k N d l u t) ∧ Parity (-1) (gradient k N d l u t) ∧
      Parity 1 (curvature k N d l u t) := by
  obtain ⟨h,j⟩ := response b
  exact ⟨reflect (h.profile u).parity t,reflect (j.profile u).parity t,
    reflect (((driven_majorant b).sub (lower_order b.one h)).profile u).parity t⟩

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.reflect
#print axioms MigrationGeometry.Carrier.LowHeight.spatial
#print axioms MigrationGeometry.Carrier.LowHeight.Channel.tick_bound
#print axioms MigrationGeometry.Carrier.LowHeight.temporal
#print axioms MigrationGeometry.Carrier.LowHeight.height_tick
#print axioms MigrationGeometry.Carrier.LowHeight.lower_order
#print axioms MigrationGeometry.Carrier.LowHeight.lower_order_time
#print axioms MigrationGeometry.Carrier.LowHeight.Peak.integrable_bound
#print axioms MigrationGeometry.Carrier.LowHeight.driven_majorant
#print axioms MigrationGeometry.Carrier.LowHeight.height_jet
#print axioms MigrationGeometry.Carrier.LowHeight.smoothCost_log
#print axioms MigrationGeometry.Carrier.LowHeight.smooth_part
#print axioms MigrationGeometry.Carrier.LowHeight.height_equation
#print axioms MigrationGeometry.Carrier.LowHeight.height_symmetry
